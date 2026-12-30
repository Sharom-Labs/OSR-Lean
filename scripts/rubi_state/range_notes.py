"""Describe and validate condition findings for the export."""

from __future__ import annotations

import extra_conditions
import implied
import status_inventory as si

from .lean_terms import and_list, open_math
from .range_data import NO_SAMPLE, RANGES_PATH

# What RUBI's rule does without an added condition: for all parameters that the condition excludes,
# or for some of them, if the range is only sufficient.
OUTCOMES = ("fails", "has no value", "can fail", "can have no value", "not examined")


def added_notes(stated: str, real: str, complex_: str) -> list[str]:
    """The notes of a condition that does not follow from RUBI's tests. scripts/extra_conditions.py
    reads them for the status page."""
    said = extra_conditions.text(open_math(si.parse_full_form(stated)))
    if real == complex_:
        return [f"added: {said}, RUBI's rule {real} without it"]
    return [f"added over {name}: {said}, RUBI's rule {how} without it"
            for name, how in (("ℝ", real), ("ℂ", complex_)) if how not in ("-", "not examined")]


def check_added(rule: str, rows: list, stated: list, rubi: list, marked: set) -> None:
    """Every condition of the statement follows from RUBI's tests by the steps of implied.py, or has
    a row that says why it follows ("follows"), or a row that names it as an addition ("added")."""
    def frozen(e):  # the arguments of a function metavariable are a list
        return tuple(map(frozen, e)) if isinstance(e, (tuple, list)) else e
    stated, rubi = [frozen(c) for c in stated], [frozen(c) for c in rubi]
    literals = {(test, text): frozen(c) for (test, text), c in marked.items()}
    said: dict = {}
    for test, text, real, complex_, why in rows:
        if test in ("added", "follows"):
            c = literals[test, text]
            if c not in stated:
                raise ValueError(f"{RANGES_PATH.name}: {rule} has no condition {text}")
            for domain, value in (("R", real), ("C", complex_)):
                if value == "-":
                    continue
                if value not in (OUTCOMES if test == "added" else ("yes",)) or (c, domain) in said:
                    raise ValueError(f"{RANGES_PATH.name}: {rule}: {test} {text}: {value}")
                if test == "follows" and not why:
                    raise ValueError(f"{RANGES_PATH.name}: {rule}: why does {text} follow?")
                said[c, domain] = test
    for c in stated:
        for domain in "RC":
            implied_ = implied.follows(c, rubi, domain)
            if implied_ and (c, domain) in said:
                raise ValueError(f"{RANGES_PATH.name}: {rule}: {c} follows from RUBI's tests (over {domain})")
            if not implied_ and (c, domain) not in said:
                raise ValueError(f"{RANGES_PATH.name}: {rule}: {c} does not follow from RUBI's tests (over "
                                 f"{domain}): it needs a row \"added\" or \"follows\"")


ONLY_CHOOSE = "RUBI's tests only choose between rules"


def range_notes(rows: list, rubi_tests: str, unconditional: bool = False) -> list[str]:
    """The notes of a rule for its rows in data/condition-ranges.tsv."""
    out = []
    added = [r for r in rows if r[0] == "added"]
    where = "over ℂ " if added and all(r[2] == "-" for r in added) else ""
    for test, stated, real, complex_, why in rows:
        if added:
            why = why.replace(ONLY_CHOOSE + ".", f"{ONLY_CHOOSE}, but {where}they do not imply every "
                              "condition that the formula needs.")
        if test == "added":
            out += added_notes(stated, real, complex_)
            continue
        if test == "follows":
            said = extra_conditions.text(open_math(si.parse_full_form(stated)))
            over = "" if real == complex_ else " over ℝ" if real == "yes" else " over ℂ"
            out.append(f"range: {said} follows from RUBI's tests{over}. {why}")
            continue
        said = "no condition" if stated == "-" else and_list(stated.split("; "))
        if test == "*":
            for name, value, other in (("ℝ", real, complex_), ("ℂ", complex_, real)):
                # A reason that names no domain is that of the exact one, if only one is.
                own = why if why.startswith(f"Over {name}") or not why.startswith("Over ") and (
                    value.startswith("exact") or not other.startswith("exact")) else ""
                if value == "exact, proved":
                    out.append(f"range over {name}: exact, proved. {own}")
                elif value == "exact" and unconditional:
                    out.append(f"range over {name}: holds for all parameters where both sides have a value. {own}")
                elif value == NO_SAMPLE:
                    out.append(f"range over {name}: sufficient; no sample outside the condition.")
                elif value == "exact" and why.startswith("Lean proves both directions"):
                    out.append(f"range over {name}: exact. {own}")
                elif value == "exact":
                    out.append(f"range over {name}: exact, by samples (scripts/check_ranges.py), not proved. {own}")
                elif value == "sufficient":
                    out.append(f"range over {name}: sufficient; not known to be necessary. {own}")
        elif test == "+":
            out.append(f"range: {said} is not one of RUBI's tests. {why}")
        elif test == "pattern":
            out.append(f"range: of the conditions that RUBI's pattern implies, the formula needs {said}. {why}")
        elif test == "all":
            rubi = (f"RUBI's tests ({rubi_tests}) and of the nonzero parameters" if rubi_tests else
                    "the nonzero parameters")
            out.append(f"range: the statement has {said} in place of {rubi} of its pattern. {why}")
        elif stated == "-":
            out.append(f"range: RUBI's test {test} is left out. {why}")
        else:
            out.append(f"range: RUBI's test {test} is replaced by {said}. {why}")
    for name, k in (("ℝ", 2), ("ℂ", 3)):
        if any(row[0] == "added" and row[k] == "not examined" for row in rows):
            out.append(f"range over {name}: not examined; RUBI's rule may hold there without the added conditions.")
    return out
