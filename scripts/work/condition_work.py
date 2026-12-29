"""Find condition-review work in the public range table and status inventory."""
from __future__ import annotations

import collections
import csv
from functools import cache
import re
from pathlib import Path

KINDS = {"r": "release", "o": "4.16.1", "l": "later list"}
DOMAINS = {"R": "real", "C": "complex"}
PROVED = {"p", "pv", "pd", "cu"}
TASK = "make the condition exact"
DONE = ("Prove the written rule without the condition, or give exact parameters and a point "
        "satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. "
        "If the condition is necessary, explain why throughout the excluded domain. "
        "One failing point does not make a range exact.")


def table(path: Path) -> list[list[str]]:
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.reader((line for line in f if line.strip() and not line.startswith("#")), delimiter="\t"))


def ranges(path: Path) -> dict[str, list[list[str]]]:
    out = collections.defaultdict(list)
    for rid, test, stated, real, complex_, why in table(path):
        out[rid].append([test, stated, real, complex_, why])
    return out


def locations(row: dict, sections: list[dict]):
    for kind, sec, n in [(row.get("k", "r"), row["s"], row["n"]), *row.get("a", [])]:
        yield f"{kind}:{sections[sec]['num']}:{n}"


def read_holds(path: Path) -> set[tuple[str, str]]:
    return {(loc, domain) for loc, domain in table(path)} if path.exists() else set()


def reserved_units(status: dict, placements: dict, reservations: set[tuple[str, str]]) -> set[str]:
    # A claim is on the whole file, so even an unrelated task in the same
    # file cannot be advertised as claimable while a review is in progress.
    locators = {loc for loc, _ in reservations}
    return {placements[rid].unit for row in status["rows"]
            if locators.intersection(locations(row, status["sections"]))
            for rec in row.get("recs", []) if (rid := "integration." + rec["id"]) in placements}


def family(declaration: str) -> str:
    name = re.split(r"Rule\d+", declaration, maxsplit=1)[-1]
    # Sine/cosine partners often differ just by the sign of the derivative.
    return re.sub(r"Arcsin|Arccos", "ArcSineOrCosine", name)


def details(rows: list[list[str]], col: int) -> tuple[list[str], str]:
    conditions = []
    reasons = []
    for test, stated, real, complex_, reason in rows:
        verdict = (real, complex_)[col]
        if test == "*" and verdict.startswith("sufficient") and reason:
            reasons.append(reason)
        if test == "*" or stated == "-" or test == "follows" or (test == "added" and verdict == "-"):
            continue
        if test == "written" and verdict == "-":
            continue
        conditions.extend(c for c in stated.split("; ") if col == 1 or not c.startswith("OffCut["))
    return list(dict.fromkeys(conditions)), " ".join(dict.fromkeys(reasons))


@cache
def written_guards(root: Path, module: str) -> dict[str, str]:
    """Verbatim fallback for older range rows without a FullForm guard."""
    path = root / (module.replace(".", "/") + ".lean")
    if not path.exists():
        return {}
    out = {}
    for name, body in re.findall(r"^def (\S+) : CalculusRule where\n((?:^ +.*\n)+)",
                                 path.read_text(encoding="utf-8"), re.M):
        if match := re.search(r"^  conditions := (.*(?:\n {4,}[^\n]*)*)", body, re.M):
            out[name] = " ".join(match[1].split())
    return out


def review_items(status, placements, rule_at, similarity, range_rows, root):
    """Yield (proof unit placement, section, work item), once per family and domain."""
    sections = status["sections"]
    exact = collections.defaultdict(list)
    by_family = collections.defaultdict(list)
    all_exact = collections.defaultdict(list)
    pending = []
    for row in status["rows"]:
        sec = sections[row["s"]]
        source = rule_at(row, sec)
        prooftable = {}
        family_ids = set()
        for rec in row.get("recs", []):
            rid = "integration." + rec["id"]
            if rid not in placements or rec.get("xc"):
                continue
            family_ids.add(rid)
            for d in DOMAINS:
                if rec.get(d) not in PROVED or not rec.get("t" + d) or d in rec.get("xd", ""):
                    continue
                p = placements[rid]
                key = (rid, d)
                if key not in prooftable or rec.get("ext"):
                    prooftable[key] = (p, rec["t" + d])
        if not family_ids:
            continue
        base = min(family_ids, key=lambda rid: (len(rid), rid))
        for d, domain in DOMAINS.items():
            col = "RC".index(d)
            extra = row.get("e", {}).get(d, "")
            proofs = [(p, theorem) for (_, dom), (p, theorem) in prooftable.items() if dom == d]
            if not proofs or row[d] not in PROVED:
                continue
            # A range is per statement, even when several variants share one Rubi rule.
            def range_of(place):
                return next((r[2 + col] for r in range_rows.get(place.id, ()) if r[0] == "*"), "")

            exact_proofs = [(p, theorem) for p, theorem in proofs if range_of(p) == "exact"]
            if exact_proofs:
                p, theorem = min(exact_proofs, key=lambda pt: (len(pt[0].id), pt[0].id))
                example = {"rule": f"{sec['num']} #{row['n']}", "id": p.id, "theorem": theorem,
                           "module": p.proofs_module, "condition": details(range_rows[p.id], col)[0],
                           "range_reason": next((r[4] for r in range_rows[p.id] if r[0] == "*"), "")}
                entry = (example, family(p.rule_declaration), source, (row["s"], row["n"], row.get("k", "r")))
                exact[d, sec["num"]].append(entry)
                by_family[d, entry[1]].append(entry)
                all_exact[d].append(entry)
            # An exact variant does not establish the range of the family.
            if any(p.id == base for p, _ in exact_proofs):
                continue
            candidates = [(p, t) for p, t in proofs if range_of(p).startswith("sufficient")]
            if not candidates and extra:
                candidates = proofs
            if not candidates:
                continue
            p, theorem = min(candidates, key=lambda pt: (len(pt[0].id), pt[0].id))
            conditions, hint = details(range_rows.get(p.id, []), col)
            if extra and extra not in conditions:
                conditions.insert(0, extra)
            if not conditions:
                guard = written_guards(root, p.stated_module).get(p.rule_declaration.rsplit(".", 1)[-1])
                if guard and guard != "[]":
                    conditions = [f"Lean statement's conditions: {guard}"]
                else:
                    # Some written rules impose no parameter guard. Here the
                    # question is the domain of their operations and branches.
                    conditions = [f"Definedness and branch conditions of the written formula in {p.stated_module}."]
            pending.append((row, sec, p, d, domain, theorem, conditions, hint, source))

    for row, sec, p, d, domain, theorem, conditions, hint, source in pending:
        f = family(p.rule_declaration)
        key = (row["s"], row["n"], row.get("k", "r"))
        examples = next((other for group in (by_family[d, f], exact[d, sec["num"]], all_exact[d])
                         if (other := [entry for entry in group if entry[3] != key])), [])
        best = None
        if examples:
            def rank(entry):
                ex, ef, other, _ = entry
                same = ef == f
                value = similarity(source.features, other.features)
                return same, value, len(set(conditions) & set(ex["condition"]))
            best_entry = max(examples, key=rank)
            same, value, overlap = rank(best_entry)
            best = {**best_entry[0], "similarity": round(value, 2), "same_family": same}
        else:
            same = False
            value = 0.0
            overlap = 0
        difficulty = "easy" if same else "medium" if value >= 0.55 else "hard"
        score = {"easy": 0, "medium": 1, "hard": 2}[difficulty] - value / 2 - min(overlap, 4) / 100
        yield p, sec, {
            "kind": "condition", "rule": f"{sec['num']} #{row['n']}",
            "numbering": KINDS[row.get("k", "r")], "id": p.id, "declaration": p.rule_declaration,
            "domain": domain, "open": [d], "task": TASK, "done": DONE,
            "difficulty": difficulty, "score": round(score, 3), "similar": best,
            "conditions_under_review": conditions, "range_hint": hint,
            "current_proof": theorem, "pattern": source.pattern, "conditions": source.conditions,
            "result": source.result,
        }
