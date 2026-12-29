"""Find condition-review work in the public range table and status inventory."""
from __future__ import annotations

import collections
import csv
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


def review_items(status, placements, rule_at, similarity, range_rows):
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
        for rec in row.get("recs", []):
            rid = "integration." + rec["id"]
            if rid not in placements or rec.get("xc"):
                continue
            for d in DOMAINS:
                if rec.get(d) not in PROVED or not rec.get("t" + d) or d in rec.get("xd", ""):
                    continue
                p = placements[rid]
                key = (rid, d)
                if key not in prooftable or rec.get("ext"):
                    prooftable[key] = (p, rec["t" + d])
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
                entry = (example, family(p.rule_declaration), source)
                exact[d, sec["num"]].append(entry)
                by_family[d, entry[1]].append(entry)
                all_exact[d].append(entry)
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
                # There need not be a named extra guard. The review is then of
                # the exact written domain, not of an invented restriction.
                conditions = ["Definedness and branch conditions of the written formula "
                              f"in `{p.stated_module}` (no separate guard recorded)."]
            pending.append((row, sec, p, d, domain, theorem, conditions, hint, source))

    for row, sec, p, d, domain, theorem, conditions, hint, source in pending:
        f = family(p.rule_declaration)
        examples = by_family[d, f] or exact[d, sec["num"]] or all_exact[d]
        best = None
        if examples:
            def rank(entry):
                ex, ef, other = entry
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
