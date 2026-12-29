"""Generate rules and render the files that would change."""

from __future__ import annotations

import collections
import pathlib
import rule_notes
import status_inventory as si

from .config import GENERATOR, LAYOUT, NOT_MIGRATED, ROOT, Unsupported
from .findings import findings
from .lean_files import (NOT_MIGRATED_HEADER, PROOFS_HEADER, UNIT, file_name, layout_row,
                         new_units, stated_text)
from .lean_terms import and_list
from .plan import load_tsv_index, plan
from .range_data import REAL_EMPTY
from .read_rules import translate_rule
from .symbols import PROGRAMS, SPECIAL_FUNCTIONS, UNSUPPORTED_WHY


def generate(export_dir: pathlib.Path):
    targets, layout = plan(export_dir)
    list_idx = load_tsv_index(ROOT / "data" / "rubi-rules.tsv")
    rel_idx = load_tsv_index(ROOT / "data" / "rubi-release-rules.tsv")
    stated, unsupported = [], []
    for r in targets:
        kind, path, n = r.name_loc
        src = rel_idx[(path, n)] if kind == "r" else list_idx[(path, n)]
        try:
            d = translate_rule(src[1:], r.legacy, r.id)
            if d["undecided"]:
                raise Unsupported("undecided test", undecided_reason(d["undecided"]))
            if d["v2"]:
                d["real_empty"] = REAL_EMPTY.get(r.id)
            stated.append((r, d))
        except Unsupported as u:
            program = rewriting_program(*(si.parse_full_form(t) for t in (src[1], src[3])))
            unsupported.append((r, Unsupported(program) if program else u))
    return targets, stated, unsupported, layout


def undecided_reason(tests: list) -> str:
    """Why a rule with these tests waits: RUBI also accepts them when it cannot decide them, and uses
    them to choose between forms of a result. A row in data/condition-ranges.tsv leaves them out."""
    names = sorted({f"Not[{c[1][0]}]" if c[0] == "Not" else c[0] for c in tests})
    return (f"the conditions contain {and_list(names)}, which RUBI also accepts for a symbol whose sign it "
            "does not know; the rule needs a row in data/condition-ranges.tsv with the condition that its "
            "formula needs")


def rewriting_program(P, R) -> str | None:
    """The program of a rule that only rewrites an arbitrary integrand, or None."""
    if P[1] != "u_":
        return None
    def programs(t):
        if isinstance(t, list):
            if t[0] in PROGRAMS:
                yield t[0]
            for a in t[1:]:
                yield from programs(a)
    return next(programs(R), None)


def unsupported_reason(u: Unsupported) -> str:
    what = u.what
    if what in PROGRAMS:
        return (f"not applicable ({GENERATOR}): the rule matches any integrand and only rewrites it with "
                f"RUBI's {what}, which {PROGRAMS[what]}; it makes no claim about particular functions, "
                "so there is nothing to prove")
    if what in UNSUPPORTED_WHY:
        why = UNSUPPORTED_WHY[what]
    elif what in SPECIAL_FUNCTIONS:
        why = f"uses {what}, a function OSR has no semantics for"
    elif u.detail:
        why = f"{u.detail} ({what})" if what not in u.detail else u.detail
    else:
        why = f"uses RUBI's {what}, which OSR has no semantics for"
    return f"unsupported ({GENERATOR}): {why}; missing symbol: {what}"


def render_all(stated, unsupported, layout: list[list[str]]) -> dict:
    """The files `--write` writes, with their new text."""
    files = {}
    by_module = collections.defaultdict(list)
    for r, d in stated:
        by_module[r.module].append((r, d))
    rows = list(layout)
    for module, items in by_module.items():
        r0 = items[0][0]
        base = module.replace(".", "/")
        # A new stated module: adding rules to an existing one would rebuild the section's proofs.
        name = file_name("Stated", [r for r, _ in items], {p.stem for p in (ROOT / base).glob("Stated*.lean")})
        files[ROOT / base / f"{name}.lean"] = stated_text(r0.home[1].rsplit("/", 1)[-1], items)
        mine = [i for i, c in enumerate(rows) if c[3].startswith(f"{module}.")]
        units = new_units(module, rows, [r for r, _ in items])
        for u in units:
            files[ROOT / (u.replace(".", "/") + ".lean")] = PROOFS_HEADER.format(
                stated=f"{module}.{name}", section=r0.section)
        # A new rule goes after the section's rows.
        at = mine[-1] + 1 if mine else len(rows)
        rows[at:at] = [layout_row(r, f"{module}.{name}", units[i // UNIT])
                       for i, (r, _) in enumerate(items)]
    if stated:
        head = LAYOUT.read_text(encoding="utf-8").splitlines()[:2]
        files[LAYOUT] = "\n".join(head + ["\t".join(c) for c in rows]) + "\n"
        notes = rule_notes.read()
        notes.update({r.id: findings(d) for r, d in stated})
        files[rule_notes.PATH] = rule_notes.render(notes, rule_notes.keys())
    # Rules other than this script's keep their reasons (written by hand) and their order.
    mine = {r.legacy: unsupported_reason(u) for r, u in unsupported}
    done = {r.legacy for r, _ in stated}
    out = []
    for line in NOT_MIGRATED.read_text(encoding="utf-8").splitlines():
        if line.startswith("#") or line == "legacy_id\treason":
            continue
        legacy, reason = line.split("\t")
        if legacy not in done:
            out.append((legacy, mine.pop(legacy, reason)))
    out += mine.items()
    files[NOT_MIGRATED] = NOT_MIGRATED_HEADER + "".join(f"{l}\t{w}\n" for l, w in out)
    return files


def print_report(targets, stated, unsupported):
    c = collections.Counter
    print(f"{len(targets)} rows without a statement: {len(stated)} stated, {len(unsupported)} unsupported")
    print("  previously listed as non-integer powers:", sum(1 for r in targets if r.status[0] == "nm"))
    print("unsupported by missing symbol:")
    for k, v in c(u.what for _, u in unsupported).most_common(60):
        print(f"  {v:5d} {k}")
    feats = c()
    for _, d in stated:
        for k in ("helpers", "roots", "heuristics"):
            if d[k]:
                feats[k] += 1
        for k in ("with", "signs", "uses_nint", "uses_rat"):
            if d[k]:
                feats[k] += 1
        if d["fractional"] or d["nint_exponents"]:
            feats["non-integer powers"] += 1
        feats["shape " + d["shape"]] += 1
        if d.get("v2"):
            feats["core v2"] += 1
            for h in d["heads"]:
                feats["core v2 head " + h] += 1
            if d["funcs"]:
                feats["core v2 function metavariables"] += 1
    for k, v in sorted(feats.items()):
        print(f"  stated with {k}: {v}")
