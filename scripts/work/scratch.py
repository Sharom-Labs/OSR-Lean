#!/usr/bin/env python3
"""Write a one-theorem scratch file for a rule (`just scratch RULE [DOMAIN] [FORM]`).

    python3 scripts/work/scratch.py integration.rubi01_01_01_02Rule006TwoLinearPowersReduction [real|complex] [v1|fractional|v2|v2fractional]

The resident checker re-elaborates the whole file it is given, so checking a
proof inside a 25-rule `Proofs<k>` module costs every proof in it. A scratch
file holds one theorem with the imports of the rule's unit, so each check is
about the cost of that one proof. Iterate there, then paste the finished
theorem into the unit's module and run the final check once.

RULE is an interchange id (`integration.` may be left out) or a rule
declaration (`OSR.Rubi.rubi01_01_01_02Rule005TwoLinearPowersRewriting`, or without `OSR.Rubi.`). The file goes to
`.scratch/<theorem>.lean` (ignored by git). Its imports are those
of the unit's module when that file exists, else the section's `Stated` and
`Lemmas` modules. A rule with core v2 heads takes the v2 forms (`v1` and
`fractional` select them), and a domain where the rule has no instance
(data/no-instance.tsv), or no point with a value of both sides
(data/no-common-domain.tsv), is refused. The body is `done`, so the first check fails with the goal
to prove; no `sorry` is ever written.
"""

from __future__ import annotations

import functools
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import layout as layout_mod  # noqa: E402
import rule_names  # noqa: E402

ROOT = layout_mod.ROOT
OUT = ROOT / ".scratch"
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(\S+)", re.M)
HEADS = re.compile(r"^noncomputable def (\w+)\.heads :", re.M)
STATEMENT = {
    "v1": "{decl}.Holds .{domain}",
    "fractional": "{decl}.HoldsForAllExponents .{domain}",
    # core v2: the head list of the rule is generated next to it as `<rule>.heads`
    "v2": "CalculusRule.HoldsForIntegerExponentsWithHeads {decl}.heads {decl} .{domain}",
    "v2fractional": "CalculusRule.HoldsForAllExponentsWithHeads {decl}.heads {decl} .{domain}",
}

V2_FORM = {"v1": "v2", "fractional": "v2fractional"}


def no_instance() -> dict[tuple[str, str], str]:
    """Reason by (rule id, domain) from data/no-instance.tsv and data/no-common-domain.tsv."""
    out = {}
    for name in ("no-instance.tsv", "no-common-domain.tsv"):
        path = ROOT / "data" / name
        lines = [l for l in path.read_text().splitlines() if l and not l.startswith("#")] if path.exists() else []
        out.update({(i, d): why for i, d, why in (l.split("\t") for l in lines[1:])})
    return out


@functools.cache
def head_rules(module: str) -> frozenset[str]:
    """The rules of a statement module that have a head list (`<rule>.heads`)."""
    path = ROOT / (module.replace(".", "/") + ".lean")
    return frozenset(HEADS.findall(path.read_text())) if path.exists() else frozenset()


def has_heads(p) -> bool:
    """Whether the rule is not v1: its statement module declares `<rule>.heads`."""
    return p.rule_declaration.rsplit(".", 1)[-1] in head_rules(p.stated_module)


def find(placements: dict, key: str):
    key = key.removeprefix("OSR.Rubi.")
    for p in placements.values():
        if p.id in (key, "integration." + key) or p.rule_declaration.removeprefix("OSR.Rubi.") == key:
            return p
    raise SystemExit(f"scratch: rule {key} is not in data/layout-v2.tsv; run `just work`, "
                     "then copy the complete rule id from the unit page")


def imports_for(p) -> list[str]:
    unit_file = ROOT / p.path
    if unit_file.exists():
        own = p.proofs_module
        return [m for m in IMPORT.findall(unit_file.read_text()) if m != own]
    section = p.proofs_module.rsplit(".", 1)[0]
    mods = [p.stated_module]
    for name in ("Lemmas", "RuleLemmas"):
        if (ROOT / (section.replace(".", "/") + f"/{name}.lean")).exists():
            mods.append(f"{section}.{name}")
    return mods


def render(p, domain: str, form: str) -> tuple[str, str]:
    namespace, short = p.rule_declaration.rsplit(".", 1)
    name = rule_names.proof_name(short, domain, all_exponents=form in ("fractional", "v2fractional"))
    statement = STATEMENT[form].format(decl=short, domain=domain)
    header = "\n".join(f"public import {m}" for m in imports_for(p))
    text = f"""module

{header}

@[expose] public section

/-! Scratch proof of `{p.rule_declaration}` ({p.id}) over {domain}, {form} statement.
Unit: `{p.path}`. Check with `just check-file {{this file}} --resident`; when it passes,
paste the theorem into the unit's module. This file is never committed. -/

namespace {namespace}

open OSR OSR.Calculus Filter Topology

theorem {name} : {statement} := by
  -- The first check fails here and prints the goal: replace `done` with the proof.
  done

end {namespace}
"""
    return name, text


def main(argv: list[str]) -> int:
    if not argv or argv[0] in ("-h", "--help"):
        print(__doc__)
        return 0 if argv else 2
    force = "--force" in argv
    argv = [a for a in argv if not a.startswith("--")]
    key = argv[0]
    domain = argv[1] if len(argv) > 1 else "real"
    form = argv[2] if len(argv) > 2 else "v1"
    if domain not in ("real", "complex") or form not in STATEMENT:
        raise SystemExit("scratch: DOMAIN is real or complex; FORM is v1, fractional, v2, or v2fractional")
    status_file = ROOT / "site" / "data.json"
    status = json.loads(status_file.read_text()) if status_file.exists() else {"sections": [], "rows": []}
    p = find(layout_mod.load(status), key)
    if why := no_instance().get((p.id, domain)):
        raise SystemExit(f"scratch: {p.id} is not applicable over {domain}: {why}")
    if form in V2_FORM and has_heads(p):
        form = V2_FORM[form]
    name, text = render(p, domain, form)
    OUT.mkdir(exist_ok=True)
    path = OUT / f"{name}.lean"
    if path.exists() and not force:
        print(f"scratch: {p.id}: {path.relative_to(ROOT)} already exists; "
              f"run `just check-file {path.relative_to(ROOT)} --resident` to check it. "
              "Use --force only to replace your edits.", file=sys.stderr)
        return 1
    path.write_text(text)
    print(path.relative_to(ROOT))
    if p.provisional:
        print("note: layout provisional (data/layout-v2.tsv not written yet); the imports may not exist")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
