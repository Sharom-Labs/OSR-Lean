"""Render Lean statements, proof headers and rule layout rows."""

from __future__ import annotations

import rule_names

from .config import PRIORITY_BASE
from .lean_terms import lean_cond, lean_expr, lean_str
from .plan import Row
from .symbols import HEADS

# ---------------------------------------------------------------- output

STATED_HEADER = """module

@[expose] public section

/-! # RUBI {title}: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

end OSR.Rubi
"""

PROOFS_HEADER = """module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import {stated}
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section {section}: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi
"""
UNIT = 25  # rules per proofs module, the unit of work

NOT_MIGRATED_HEADER = ("# Rubi rules with no OSR statement, and why (read by scripts/Export.lean and "
                       "scripts/state_rubi_rules.py).\nlegacy_id\treason\n")


def rule_imports(d: dict) -> list[str]:
    if not d.get("v2"):
        return ["OSR.Rubi.Stated.Common"]
    return ["OSR.HeadSemantics", "OSR.Rubi.Stated.Common"] + sorted({HEADS[h][1] for h in d["heads"]})


def render_rule(r: Row, d: dict) -> str:
    lines = [f"/-- {r.description} -/",
             f"def {r.decl} : CalculusRule where",
             f"  id := {lean_str(r.id)}; legacyId := some {lean_str(r.legacy)}",
             f"  shape := .{d['shape']}; x := {lean_str(d['x'])}",
             f"  body := {lean_expr(d['body'])}",
             f"  result := {lean_expr(d['result'])}"]
    if d["integrals"]:
        ints = ",\n    ".join(f"({lean_str(h)}, {lean_expr(H)})" for h, H in d["integrals"])
        lines.append(f"  integrals := [{ints}]")
    if d["substs"]:
        sb = ",\n    ".join(f"({lean_str(h)}, {lean_expr(g)})" for h, g in d["substs"])
        lines.append(f"  substs := [{sb}]")
    if d["independent"]:
        lines.append(f"  independent := [{', '.join(lean_str(v) for v in d['independent'])}]")
    if d["conditions"]:
        cs = ",\n    ".join(lean_cond(c) for c in d["conditions"])
        lines.append(f"  conditions := [{cs}]")
    if d.get("excluded"):
        lines.append(f"  excluded := [{', '.join(lean_expr(e) for e in d['excluded'])}]")
    for key, field in (("off_cut_real", "offCutReal"), ("off_cut_complex", "offCutComplex")):
        if d.get(key):
            lines.append(f"  {field} := [{', '.join(lean_expr(e) for e in d[key])}]")
    lines.append(f"  priority := {PRIORITY_BASE + r.idx}")
    lines.append(f"  description := {lean_str(r.description)}")
    if r.name_loc[0] == "r":
        lines.append(f"  provenance := release {lean_str(r.locator)}")
    elif r.name_loc[0] == "l":
        lines.append(f"  provenance := migratedList {lean_str(r.legacy)} {lean_str(r.locator)}")
    else:
        lines.append(f"  provenance := migrated {lean_str(r.legacy)} {lean_str(r.locator)}")
    if d.get("v2"):
        hs = ", ".join(HEADS[h][0] for h in d["heads"])
        lines += ["", f"/-- The heads `{r.decl}` uses, with their registered meanings. -/",
                  f"noncomputable def {r.decl}.heads : List OSR.HeadSemantics := [{hs}]"]
    return "\n".join(lines) + "\n"


def stated_text(title: str, items: list) -> str:
    """A new stated module."""
    text = STATED_HEADER.format(title=title)
    imports = "".join(f"public import {m}\n" for m in sorted({m for _, d in items for m in rule_imports(d)}))
    text = text.replace("module\n\n", f"module\n\n{imports}\n", 1)
    end = "\nend OSR.Rubi\n"
    body = "\n".join(render_rule(r, d) for r, d in items)
    return (text[:-len(end)] + "\nsection\n\nopen OSR OSR.Calculus OSR.Rubi.Stated.Common\n\n"
            + body + "\nend\n" + end)


def file_name(prefix: str, rules: list[Row], taken: set[str]) -> str:
    """The name of a new file for `rules`, such as `ProofsRules012To036`, and not one that is `taken`."""
    a, b = min(r.number for r in rules), max(r.number for r in rules)
    name = f"{prefix}Rule{a:03}" if a == b else f"{prefix}Rules{a:03}To{b:03}"
    return next(n for n in (name, *(f"{name}Part{k}" for k in range(2, 100))) if n not in taken)


def new_units(module: str, rows: list[list[str]], rules: list[Row]) -> list[str]:
    """Names of new proofs modules for the rules, next to the section's existing ones (which other
    work is using, and which new rules must not make Lean rebuild)."""
    have, out = {c[3].rsplit(".", 1)[1] for c in rows if c[3].startswith(module + ".")}, []
    for k in range(0, len(rules), UNIT):
        out.append(file_name("Proofs", rules[k:k + UNIT], have))
        have.add(out[-1])
    return [f"{module}.{name}" for name in out]


def layout_row(r: Row, stated: str, proofs: str) -> list[str]:
    decl = f"OSR.Rubi.{r.decl}"
    return [r.id, r.section, stated, proofs, decl, " ".join(rule_names.layout_names(decl))]
