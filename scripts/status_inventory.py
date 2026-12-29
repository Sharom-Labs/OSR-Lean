#!/usr/bin/env python3
"""Status inventory of Rubi's integration rules in OSR.

Reads an export directory written by `just export` (`integration.osr.json`
and `integration.report.json`), the vendored Rubi rule lists in `data/`, and
`data/tracking-issues.json`, and writes `site/data.json` (the status page's
data), `STATUS.md`, and the status block of `README.md`. With `--issues DIR`
it also writes one tracking-issue body per chapter.

    python3 scripts/status_inventory.py EXPORT_DIR [--rules TSV] [--release-rules TSV]
        [--commit REV] [--issue-map FILE] [--issues DIR]

Rules are identified across the rule list (`data/rubi-rules.tsv`) and the
Rubi 4.17.3.0 release (`data/rubi-release-rules.tsv`) by their pattern,
conditions, and result after normalization (`Star` read as `Multiply`, `Add`
and `Multiply` flattened, commutative arguments sorted, conditions compared
as a set, pattern variables renamed in order of first appearance). Each
distinct rule of either list is one row, placed at its section and number
in the release where the release has it, else at its 4.16.1 or list locator;
the row keeps every other locator. Release entries in Lean (`rubi@<commit>:`
legacy ids) count for their row like any other record.

A row gets one status per domain, the best over the v1 records of all its
locators (the rule as transcribed and its strengthened, corrected, or
generalized variants, except those that `data/special-case-variants.tsv`
lists, which cover only a special case of the rule): proved > proved with a
provisional mapping > proved under an extension (e.g. `fractional_powers/1`,
from `integration.<name>.json` in the export directory) > unproved >
unsupported > refuted, except that a counterexample under an extension makes a
row refuted where its best v1 status is unproved (the v1 statement says nothing
at non-integer exponents). Rows refuted under an extension are also counted as
such. A rule that uses the imaginary unit, or that `data/no-instance.tsv` or
`data/no-common-domain.tsv` lists, is "not applicable" where it would be unsupported. A complex refutation
listed in `data/complex-special-points.tsv` counts as "refuted, but may hold at
ordinary points" (ranked just above refuted). Rows without a record are
"unsupported" if the report lists them as not migrated with a reason starting
"unsupported" (they use a symbol or construct OSR has no semantics for),
"non-integer powers, not yet stated" if it lists them otherwise, and "not
started" if it does not list them. Rows with an extension proof are also
counted as such, whatever their status.

A proof counts only for what its statement says (scripts/statement_content.py): a statement that
the integral equals itself gives "only restates the integral", and a statement with a constant where
RUBI has any function of x gives "proved for constant u only". A statement that holds for every way to
write the integrand, with the condition that it is a right one, gives "holds if the expansion is
right": RUBI's own expansion isn't checked by it. None of the three counts as proved; another proof of the rule can still
make it proved. A rule of RUBI that returns the integral as it is has the status "Rubi gives no
answer" in both domains, whatever its records are.

Output is deterministic for the same inputs. Standard library only.
"""

from __future__ import annotations

import argparse
import gc
import collections
from collections.abc import Callable
from fractions import Fraction
import hashlib
import json
import pathlib
import re
import sys

from extra_conditions import extra_text
import statement_content

from rubi_status.codes import (CLAIM_URL, CONTRIBUTING_URL, DOMAINS, INTEGER_ONLY, KINDS, LABELS,
                               LEGACY, ORDER, PROOF, RANK, REPO_URL, ROOT, SITE_URL, SYMBOL,
                               chapter_of, fmt, parse_legacy, section_key, split_section)
from rubi_status.exponents import (_forces, _op, _solve, _sub, exponent_class, integer_facts,
                                   is_integer, lin)
from rubi_status.inventory import build, compact
from rubi_status.project_summary import (README_BEGIN, README_END, content_counts, issue_body,
                                         issue_title, readme_status, real_open, section_line,
                                         stated_note, update_readme)
from rubi_status.record_status import (branch_cuts, check_examined, content_status, counted_in,
                                       excluded_points, extension_name, first_finding,
                                       load_extensions, load_no_instance, load_ranges,
                                       load_reasons, load_special_cases, load_special_points,
                                       on_part_of_domain, only_with, record_status, uses_symbol,
                                       variant_only)
from rubi_status.rule_lists import (RULE_CACHE, _COMMUTATIVE, _NAME, _PATTERN_VAR, _TOKEN, _key,
                                    _normalize, canonical_rule, compute_rules, load_rules,
                                    parse_full_form)
from rubi_status.status_page import (content_note, exponent_note, extra_note, integer_only,
                                     placement, proved, provisional, range_note, refuted_note,
                                     sec_name, snapshot, special_note, status_md, table_columns,
                                     table_head, table_row, toolchain, unstated)


def main(argv=None) -> int:
    gc.disable()  # one short run over 150 MB of JSON: collecting costs seconds and frees nothing
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("export", type=pathlib.Path, help="export directory written by `just export`")
    ap.add_argument("--rules", type=pathlib.Path, default=ROOT / "data" / "rubi-rules.tsv",
                    help="vendored Rubi rule list (default: data/rubi-rules.tsv)")
    ap.add_argument("--release-rules", type=pathlib.Path, default=ROOT / "data" / "rubi-release-rules.tsv",
                    help="vendored rule list of the release (default: data/rubi-release-rules.tsv)")
    ap.add_argument("--commit", default="", help="commit of this repository the export was made from")
    ap.add_argument("--issue-map", type=pathlib.Path, default=ROOT / "data" / "tracking-issues.json",
                    help='JSON object from chapter number to tracking-issue URL, e.g. {"4": "https://…/issues/12"} '
                         "(default: data/tracking-issues.json, if present)")
    ap.add_argument("--out", type=pathlib.Path, default=ROOT, help="repository root to write into")
    ap.add_argument("--issues", type=pathlib.Path, help="also write chapter tracking-issue bodies here")
    a = ap.parse_args(argv)

    export = json.loads((a.export / "integration.osr.json").read_text(encoding="utf-8"))
    report = json.loads((a.export / "integration.report.json").read_text(encoding="utf-8"))
    issue_map = json.loads(a.issue_map.read_text(encoding="utf-8")) if a.issue_map and a.issue_map.exists() else {}
    rules = load_rules(a.rules)
    if not rules:
        sys.exit(f"no Rubi rules found in {a.rules}")
    data = build(export, report, rules, load_rules(a.release_rules), issue_map, a.commit,
                 load_extensions(a.export))

    site = a.out / "site"
    site.mkdir(parents=True, exist_ok=True)
    (site / "data.json").write_text(
        json.dumps(data, ensure_ascii=False, separators=(",", ":"), sort_keys=True) + "\n", encoding="utf-8")
    (a.out / "STATUS.md").write_text(status_md(data), encoding="utf-8")
    update_readme(a.out / "README.md", data)
    if a.issues:
        a.issues.mkdir(parents=True, exist_ok=True)
        titles = ["# Tracking issues", "", "Create each issue with the label `tracking`, this title, and the body file.", ""]
        for c in data["chapters"]:
            if not c["rubi"]["total"]:
                continue
            name = f"chapter-{c['num']}.md"
            (a.issues / name).write_text(issue_body(data, c), encoding="utf-8")
            titles.append(f"- `{name}`: {issue_title(c)}")
        (a.issues / "TITLES.md").write_text("\n".join(titles) + "\n", encoding="utf-8")

    t = data["meta"]["rubi"]
    m = data["meta"]
    print(f"{fmt(m['list_rules'])} list rules and {fmt(m['release_rules'])} release rules -> "
          f"{fmt(m['rubi_rules'])} distinct rules "
          f"(home: {fmt(m['home_release'])} release, {fmt(m['home_416'])} 4.16.1, {fmt(m['home_list'])} list; "
          f"{fmt(m['release_only'])} release only); {fmt(m['release_stated'])} release entries stated")
    for d in "RC":
        print(f"  {SYMBOL[d]}: " + ", ".join(f"{m['labels'].get(k, 'with an extension proof')} {fmt(v)}"
                                           for k, v in t[d].items()))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
