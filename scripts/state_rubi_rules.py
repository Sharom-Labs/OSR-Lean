#!/usr/bin/env python3
"""State the Rubi rules that have no statement yet as OSR v1 rule data.

Reads the vendored rule lists (`data/rubi-rules.tsv`, `data/rubi-release-rules.tsv`)
and an export directory written by `just export` (to know which rules already
have a record). A rule it can state is added, unproved, to its section:

* its declaration, `OSR.Rubi.rubi<section>Rule<n>` (`Version4_16Rule<n>` for a rule
  only the converted list has), in a new module
  `OSR/Rubi/Chapter<n>/Section<n>/StatedRules<first>To<last>.lean`
  (`Section<n>Version4_16` for a list section whose number the release uses for
  another section); a rule with core v2 constructs is followed by `<rule>.heads`.
  Append to the name what the integrand is and what the rule does, in the
  declaration, its id, and its rows alike (CONTRIBUTING.md, Names);
* a new, empty proofs module for every 25 of the section's new rules;
* a row in `data/layout-v2.tsv`, which is how the exporter finds it, and
* its findings in `data/rule-notes.tsv`.

Nothing already in those files changes. A rule it cannot state is listed in
`data/not-migrated.tsv` with the reason and the missing symbol (status
"unsupported"). Proofs are never listed: they are found by name (AGENTS.md).

    python3 scripts/state_rubi_rules.py [EXPORT_DIR] [--write | --check] [--report]

A rule counts as stated when the export has a record for any locator of its
row (see scripts/status_inventory.py), or the layout has a row for it. `--check`
fails if `--write` would change a file; `--report` prints the counts per
category.

The translation follows the conventions of the existing transcriptions
(docs/integration.md, Encoding; the `v1_faithfulness.py` projection of
OpenSymbolicRules/Integration) and the additions documented in
docs/fork-changes.md ("Mechanically stated rules"):

* `Int[F, x] := G` becomes `int(λx. F) ⟶ λx. G`; residual `Int[H, x]` are
  holes, `Subst[Int[H, x], x, g]` a hole evaluated at `g`;
* n-ary `Add` and `Multiply` (and `Star`) are left-nested binary chains;
  `Sqrt[u]` is `root(u, 2)`, `E^u` is `exp(u)`, `Acot[u]` is `arctan(1/u)`,
  `Acoth[u]` is `arctanh(1/u)` (likewise `Asec`, `Acsc`, `Asech`, `Acsch`,
  which Mathematica defines as the inverse functions at `1/u`);
* optional wildcards are ordinary metavariables;
* `FreeQ` is the `independent` constraint; a metavariable with a numeric
  condition (which only numbers satisfy) is declared independent too;
* conditions are put in conjunctive normal form and mapped to `Cond`
  (`ne`, `eq`, `gt`, `ge`, `int`, `nint`, `rat`, `or`);
* Rubi's value-preserving helpers (`Simp`, `Dist`, `ExpandIntegrand`, …) are
  read as the value they compute, `With` constants are substituted, and
  `Rt[u, n]` is read as the principal root `u^(1/n)` (`root(u, 2)` for n = 2);
* tests that only order Rubi's choice between rules by the form of terms
  (`SimplerQ`, `LeafCount`, …) are heuristics: they are read as satisfied and
  recorded in a `heuristic:` finding.

Standard library only; output is deterministic for the same inputs.
"""

from __future__ import annotations


import argparse
import collections
import functools
import json
import pathlib
import re
import sys
from fractions import Fraction

from rubi_state.config import ROOT

sys.path.insert(0, str(ROOT / "scripts"))
import rubi_readings
import rubi_shapes  # noqa: E402
import rule_names  # noqa: E402
import extra_conditions  # noqa: E402
import implied  # noqa: E402
import rule_notes  # noqa: E402
import status_inventory as si  # noqa: E402

from rubi_state.compat import *  # keep imports through the original command module

from types import ModuleType

import remembered  # noqa: E402
from rubi_state import range_data, range_notes as range_note_tools, read_rules
from rubi_status import inventory


class _StateModule(ModuleType):
    """Keep maintainer tools' overrides connected to the code that uses them."""

    def __setattr__(self, name, value):
        if name == "RANGES":
            range_data.RANGES = value
        elif name == "check_added":
            range_note_tools.check_added = value
        super().__setattr__(name, value)


sys.modules[__name__].__class__ = _StateModule


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("export", nargs="?", type=pathlib.Path, default=ROOT / "generated")
    ap.add_argument("--write", action="store_true", help="add the rules to the sources")
    ap.add_argument("--check", action="store_true",
                    help="fail if --write would change a file, or if a variant of a rule "
                         "with no instance over ℝ has neither a row in data/no-instance.tsv nor a proved sibling, if "
                         "data/special-case-variants.tsv names a rule that does not exist, or if a "
                         "stated rule leaves out other points than BRANCH_CUTS and EXCLUDED_POINTS say")
    ap.add_argument("--report", action="store_true", help="print counts per category")
    a = ap.parse_args(argv)
    missing = [f for f in ("integration.osr.json", "integration.report.json")
               if not (a.export / f).exists()]
    if missing:
        ap.error(f"{a.export} has no {' or '.join(missing)}: run `just export` first, or give the "
                 "directory of an export as the argument")
    if a.check:
        read_rules.memory = remembered.Memory("rule-data", lambda: remembered.scripts_of(__file__))
        inventory.memory = remembered.Memory("exponents", lambda: remembered.scripts_of(inventory.__file__))
    targets, stated, unsupported, layout = generate(a.export)
    files = render_all(stated, unsupported, layout)
    if not stated:
        ranged_files(files, layout)
    files = {p: text for p, text in files.items()
             if not p.exists() or p.read_text(encoding="utf-8") != text}
    if a.report or not (a.write or a.check):
        print_report(targets, stated, unsupported)
    if a.check:
        for p in files:
            print(f"differs: {p.relative_to(ROOT)}")
        rows = [line.split("\t") for line in
                (ROOT / "data" / "layout-v2.tsv").read_text(encoding="utf-8").splitlines()]
        ids = [row[0] for row in rows]
        special = si.load_special_cases()
        missing = variants_without_row(ids, proved_over_reals(r for r in rows if r[0].startswith("integration.")),
                                       special={i for i, d in special if d == "R"})
        for i in missing:
            print(f"no row in data/no-instance.tsv: {i}, but its rule has one for the real domain")
        unknown = sorted({i for i, _ in special} - set(ids))
        for i in unknown:
            print(f"no such rule: {i} (data/special-case-variants.tsv)")
        left_out = check_left_out()
        for line in left_out:
            print(f"points left out differ: {line}")
        if files or missing or unknown or left_out:
            return 1
        print("up to date")
    if a.write:
        for p, text in files.items():
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text, encoding="utf-8")
        print(f"wrote {len(files)} files: {len(stated)} rules stated, {len(unsupported)} unsupported")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
