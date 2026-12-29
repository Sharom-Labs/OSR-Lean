"""Classify individual export records and read their extra conditions."""

from __future__ import annotations

import json
import pathlib
import re
import sys
import statement_content

from .codes import PROOF, ROOT, SYMBOL

def record_status(v: dict) -> str:
    s = v["status"]
    if s == "proved":
        return "p" if v.get("certified") else "pv"
    return {"counterexample": "r", "unproved": "u", "unsupported": "x"}[s]


def content_status(rule: dict, facts: dict, status: str) -> str:
    """The status of a record, given what its statement says (scripts/statement_content.py). A proof for
    integer exponents only keeps its status, also if it has a constant for a function (see `build`)."""
    if facts["no_answer"]:
        return "no"
    if status in PROOF and statement_content.restates(rule, facts):
        return "re"
    if status in PROOF and statement_content.assumes_expansion(rule):
        return "ex"
    if status in ("p", "pv", "pd") and statement_content.constant_functions(rule, facts):
        return "cu"
    return status


def load_no_instance(path: pathlib.Path = ROOT / "data" / "no-instance.tsv") -> set[tuple[str, str]]:
    """The (rule id, domain) pairs whose conditions leave no point where the integrand is defined."""
    lines = path.read_text(encoding="utf-8").splitlines()
    return {tuple(x.split("\t")[:2]) for x in lines if x and not x.startswith("#")}


def load_reasons(path: pathlib.Path) -> dict[tuple[str, str], str]:
    """(rule id, domain) -> the reason, from a file with these three columns."""
    lines = path.read_text(encoding="utf-8").splitlines()
    rows = [x.split("\t") for x in lines if x and not x.startswith("#")][1:]
    return {(i, d): why for i, d, why in rows}


def load_special_cases(path: pathlib.Path = ROOT / "data" / "special-case-variants.tsv") -> dict[tuple[str, str], str]:
    """The variants that cover only a special case of their rule: (variant id, "R" or "C") -> the case.
    A row whose third column is "real" or "complex" holds in that domain alone."""
    out = {}
    for x in path.read_text(encoding="utf-8").splitlines():
        if x and not x.startswith("#"):
            i, case, *domain = x.split("\t")
            if domain not in ([], ["real"], ["complex"]):
                raise ValueError(f"{path.name}: unknown domain {domain} of {i}")
            out |= {(i, d): case for d in ({"real": "R", "complex": "C"}[domain[0]] if domain else "RC")}
    return out


def counted_in(recs: list[dict], d: str) -> list[dict]:
    """The records that count for the status of a rule in the domain `d`."""
    return [r for r in recs if d not in r.get("xd", "")] or recs


def check_examined(rule: dict, status: dict[str, str]) -> None:
    """A rule proved in a domain needs an outcome there for each of its added conditions: without one
    the page can not say whether it is proved as RUBI writes it (data/condition-ranges.tsv, "added")."""
    for d, name in (("R", "ℝ"), ("C", "ℂ")):
        if status.get(d) in ("p", "pv", "pd") and any(
                f.startswith(f"range over {name}: not examined") for f in rule.get("findings") or []):
            raise ValueError(f"{rule['id']}: proved over {name}, but an added condition is \"not examined\" there")


def only_with(counted: list[dict], extra: dict[tuple[str, str], str], d: str) -> str:
    """The extra conditions that every proof of a rule in the domain `d` asks for, or "" if one of
    them is for the rule as RUBI writes it."""
    proofs = [extra.get((r["id"], d), "") for r in counted if r.get(d) in ("p", "pv", "pd", "cu")]
    return "; or: ".join(dict.fromkeys(proofs)) if proofs and all(proofs) else ""


def variant_only(counted: list[dict], extra: dict[tuple[str, str], str], d: str) -> bool:
    """Whether the rule itself is proved on part of the domain, and only a variant with an extra
    condition on all of it."""
    asks = [(r.get(d), extra.get((r["id"], d), "")) for r in counted]
    return ("pd", "") in asks and all(more for status, more in asks if status in ("p", "pv"))


def load_ranges(path: pathlib.Path = ROOT / "data" / "condition-ranges.tsv") -> dict[str, dict[str, str]]:
    """Rule id -> {"R": "exact" or "sufficient", "C": ...}, from its row for the whole rule.
    "sufficient, no sample outside" counts as "sufficient"."""
    out = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        c = line.split("\t")
        if line and not line.startswith("#") and c[1] == "*":
            out[c[0]] = {d: v.split(",")[0] for d, v in zip("RC", c[3:5]) if v != "-"}
    return out


def uses_symbol(x, cd: str, name: str) -> bool:
    if isinstance(x, dict):
        return (x.get("cd") == cd and x.get("name") == name) or any(uses_symbol(v, cd, name) for v in x.values())
    return isinstance(x, list) and any(uses_symbol(v, cd, name) for v in x)


def on_part_of_domain(rule: dict, status: str) -> str:
    """The status over ℝ: "pd" for a proof of a rule that leaves out the points where a function of
    its result has no real value."""
    if status in ("p", "pv") and uses_symbol(rule.get("conditions"), "osr1", "off_cut_real"):
        return "pd"
    return status


def load_special_points(path: pathlib.Path = ROOT / "data" / "complex-special-points.tsv") -> set[tuple[str, str]]:
    """The (rule id, semantics) pairs whose complex refutation is counted as "b"."""
    lines = path.read_text(encoding="utf-8").splitlines()
    return {tuple(x.split("\t")[:2]) for x in lines if x and not x.startswith("#")}


def excluded_points(rule: dict) -> str:
    """`where c + d x ≠ 0` for a rule that leaves out points (written by OSRExport/CalculusText.lean)."""
    for f in rule.get("findings") or []:
        if m := re.match(r"excluded points: stated (where .*?);", f):
            return m[1]
    return ""


def branch_cuts(rule: dict, status: dict) -> str:
    """`where 1 - c x is not 0 or a negative real number` for a rule that leaves out a branch cut
    (written by OSRExport/CalculusText.lean), for each domain in which the rule is proved."""
    out = []
    for f in rule.get("findings") or []:
        if (m := re.match(r"branch cut over ([RC]): stated (where .*?);", f)) and status[m[1]] in (
                "p", "pv", "pd"):
            out.append(f"over {SYMBOL[m[1]]} {m[2]}")
    return ", and ".join(out)


def first_finding(rule: dict) -> str:
    f = rule.get("findings") or ""
    if isinstance(f, list):
        f = f[0] if f else ""
    f = " ".join(str(f).split())
    return f if len(f) <= 280 else f[:277] + "…"


def load_extensions(export_dir: pathlib.Path) -> list[dict]:
    """Extension record files of the Integration export, e.g. integration.fractional_powers.json."""
    out = []
    for f in sorted(export_dir.glob("integration.*.json")):
        if f.name in ("integration.osr.json", "integration.report.json") or ".report." in f.name:
            continue
        data = json.loads(f.read_text(encoding="utf-8"))
        if isinstance(data, dict) and "extension" in data and "records" in data:
            out.append(data)
    return out


def extension_name(data: dict) -> str:
    names = {v.get("extension") for rec in data["records"] for v in rec["verification"]} - {None}
    if len(names) != 1:
        sys.exit(f"extension file with {len(names)} extension names: {sorted(map(str, names))}")
    return names.pop()
