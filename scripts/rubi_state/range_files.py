"""Read the existing Lean statement and apply its range and head metadata."""

from __future__ import annotations

import pathlib
import re
import rule_notes
from . import range_data, range_notes as range_note_tools

from .config import ROOT
from .lean_terms import lean_cond
from .plan import load_tsv_index
from .range_data import RANGES_PATH
from .range_notes import range_notes
from .read_rules import translate_rule
from .symbols import HEADS


def stated_rule(row: list[str]) -> tuple[pathlib.Path, str, str]:
    """The file, the text, and the conditions of a rule's statement, from its row in
    data/layout-v2.tsv."""
    name = row[4].rsplit(".", 1)[-1]
    files = [ROOT / (module.replace(".", "/") + ".lean") for module in (row[2], row[3])]
    # A variant can be stated with its proof, or in another file of the section.
    for path in files + sorted(set(files[0].parent.glob("*.lean")) - set(files)):
        text = path.read_text(encoding="utf-8")
        for form in (r" where\n(?:(?!\n\n).)*?\n  conditions := (\[.*?\])\n  \w+ :=.*?(?=\n\n)",
                     r" :=\s*\{ ?[\w.]+ with(?:(?!\n\n).)*? conditions := (.*?) ?\}(?=\n\n)"):
            if m := re.search(rf"^(?:@\[.*?\] )?def {re.escape(name)} : CalculusRule{form}", text, re.M | re.S):
                # What follows the conditions would be taken for a part of them, and lost.
                if re.search(r"\n\s*\w+ :=", m[1]):
                    raise ValueError(f"{row[0]}: conditions must be the last field of the statement")
                return path, m[0], m[1]
        # A rule without conditions has no line for them.
        if (m := re.search(rf"^def {re.escape(name)} : CalculusRule where\n(?:(?!\n\n).)*(?=\n\n)", text, re.M | re.S)) \
                and "\n  conditions := " not in m[0]:
            return path, m[0], "[]"
    raise ValueError(f"{row[0]} has no statement in a form that {RANGES_PATH.name} can change")


def legacy_id(row: list[str], text: str) -> str:
    """The legacyId in the text of a statement; `s!"{name}:2"` has the string `name` of a file of the section."""
    legacy = re.search(r'legacyId := some (?:s!)?"([^"]*)"', text)[1]
    if name := re.search(r"\{([\w.]+)\}", legacy):
        section = (ROOT / (row[2].replace(".", "/") + ".lean")).parent
        found = (re.search(rf'def {re.escape(name[1])} : String := "([^"]*)"', f.read_text(encoding="utf-8"))
                 for f in sorted(section.glob("*.lean")))
        legacy = legacy.replace(name[0], next(m[1] for m in found if m))
    return legacy


def with_heads(files: dict, path: pathlib.Path, name: str) -> None:
    """Give a rule its (empty) list of heads: Cond.defined is a core v2 construct, so the rule is
    proved by CalculusRule.HoldsForAllExponentsWithHeads."""
    whole = files.get(path) or path.read_text(encoding="utf-8")
    if re.search(rf"def {re.escape(name)}\.heads\b", whole):
        return
    end = whole.index("\n\n", re.search(rf"^(?:@\[.*?\] )?def {re.escape(name)} : CalculusRule", whole, re.M).start())
    whole = (whole[:end] + f"\n\n/-- The heads `{name}` uses, with their registered meanings. -/\n"
             f"noncomputable def {name}.heads : List OSR.HeadSemantics := []" + whole[end:])
    if "import OSR.HeadSemantics\n" not in whole:
        whole = whole.replace("public import ", "public import OSR.HeadSemantics\npublic import ", 1)
    files[path] = whole


def inherited_statement(text: str, layout: dict[str, list[str]]) -> bool:
    """Written variants can inherit their locator from a registered parent."""
    parent = re.search(r"\{\s*([\w.]+) with", text)
    return bool(parent and any(row[4].rsplit(".", 1)[-1] == parent[1].rsplit(".", 1)[-1]
                               for row in layout.values()))


def ranged_files(files: dict, layout: list[list[str]]) -> None:
    """Add to `files` the statements and notes that data/condition-ranges.tsv changes."""
    rows = {c[0]: c for c in layout}
    list_idx = load_tsv_index(ROOT / "data" / "rubi-rules.tsv")
    rel_idx = load_tsv_index(ROOT / "data" / "rubi-release-rules.tsv")
    notes = rule_notes.read()

    def flat(t):
        return re.sub(r"\.int\((-?\d+)\)", r".int\1", re.sub(r"\s+", "", t)).replace("]++[", ",")
    for i, rs in range_data.RANGES.items():
        if i not in rows:
            raise ValueError(f"{RANGES_PATH.name}: no such rule: {i}")
        path, text, old = stated_rule(rows[i])
        if any(r[0] == "written" for r in rs):
            # Some variants use a source-domain predicate with the exact written body as
            # an argument. Keep that Lean statement rather than regenerating it from RUBI.
            if (not any(x.startswith("strengthened:") for x in notes.get(i, []))
                    or not all(r[0] == "written" and r[1] != "-" and r[4] for r in rs)
                    or old == "[]" or not ("legacyId" in text or inherited_statement(text, rows))):
                raise ValueError(f"{RANGES_PATH.name}: invalid written conditions for {i}")
            continue
        main = text if "legacyId" in text else stated_rule(rows[i.removesuffix("Nondegenerate")])[1]
        legacy = legacy_id(rows[i], main)
        where, n = legacy.split(":", 1)[1].rsplit(":", 1)
        src = (rel_idx[(where.removesuffix(".m"), int(n))] if legacy.startswith("rubi@")
               else list_idx[(where, int(n))])
        d, rubi = translate_rule(src[1:], legacy, i), translate_rule(src[1:], legacy)
        # A condition of the rule that the statement did without stays out.
        keep = [c for c in d["conditions"]
                if c in d["ranged"] or c not in rubi["conditions"] or flat(lean_cond(c)) in flat(old)]
        if not any(x.startswith("strengthened:") for x in notes.get(i, [])):  # a variant names its conditions itself
            range_note_tools.check_added(i, rs, keep, rubi["conditions"], d["marked"])
        new = "[" + ",\n    ".join(lean_cond(c) for c in keep) + "]"
        if flat(old) != flat(new):
            if old not in text:
                raise ValueError(f"{i} has no line for its conditions; state it again")
            whole = files.get(path) or path.read_text(encoding="utf-8")
            files[path] = whole.replace(text, text.replace(old, new))
        if "'defined'" in str(keep):
            with_heads(files, path, rows[i][4].rsplit(".", 1)[-1])
        update_heads(files, path, rows[i][4].rsplit(".", 1)[-1], d["heads"])
        gone = ["range", "added: ", "added over "] + ([] if d["signs"] else ["signs: "]) + (
            ["nonzero: "] if any(r[0] in ("pattern", "all") for r in rs) else []) + (
            ["conditions: "] if any(r[0] == "all" for r in rs) else [])
        notes[i] = [x for x in notes.get(i, []) if not x.startswith(tuple(gone))] + range_notes(
            rs, rubi["conditions_text"], not keep)
    if range_data.RANGES:
        notes = {i: [x.strip() for x in xs] for i, xs in notes.items()}
        files[rule_notes.PATH] = rule_notes.render(notes, rule_notes.keys())


def update_heads(files: dict, path: pathlib.Path, name: str, heads: list) -> None:
    """Drop the heads from the list of a stated rule that its new conditions no longer have.

    The export wants exactly the heads of the rule, but takes any list for a rule without heads."""
    if not heads:
        return
    whole = files.get(path) or path.read_text(encoding="utf-8")
    m = re.search(rf"^noncomputable def {re.escape(name)}\.heads : List OSR\.HeadSemantics := \[(.*)\]$", whole, re.M)
    if m and m[1]:
        used = {HEADS[h][0] for h in heads}
        kept = ", ".join(h for h in m[1].split(", ") if h in used)
        if used <= set(m[1].split(", ")) and kept != m[1]:
            files[path] = whole[:m.start(1)] + kept + whole[m.end(1):]
