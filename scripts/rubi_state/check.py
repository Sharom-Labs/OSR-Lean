"""Check the written cuts and the recorded real-domain coverage."""

from __future__ import annotations

import collections
import re
import rule_names

from .branch_cuts import BRANCH_CUTS
from .config import ROOT
from .excluded_points import EXCLUDED_POINTS
from .lean_terms import lean_expr
from .plan import load_tsv_index
from .range_data import REAL_EMPTY
from .read_rules import translate_rule

# The tables of points left out: field of the translated rule -> field of `CalculusRule`.
LEFT_OUT = {"excluded": "excluded", "off_cut_real": "offCutReal", "off_cut_complex": "offCutComplex"}


def stated_left_out(texts) -> dict[str, dict[str, str]]:
    """legacy id -> the fields of `LEFT_OUT` in the statement of the rule, from the texts of the
    `Stated` modules. Variants choose their own and are not included."""
    found = collections.defaultdict(dict)
    for text in texts:
        strings = dict(re.findall(r'^def ([\w.]+) : String := "([^"]*)"', text, re.M))
        text = re.sub(r's!"\{([\w.]+)\}', lambda m: '"' + strings.get(m[1], m[1]), text)  # s!"{name}:2"
        for block in re.split(r"^def ", text, flags=re.M)[1:]:
            head = re.search(r'id := "([^"]*)";?\s+legacyId := some "([^"]*)"', block)
            if head:
                fields = {f: re.search(rf"^  {f} := (\[.*?\])\n(?=  \w+ :=|\n|\Z)", block, re.M | re.S)
                          for f in LEFT_OUT.values()}
                found[head[2]][head[1]] = {f: " ".join(m[1].split()) for f, m in fields.items() if m}
    return {legacy: fields for legacy, ids in found.items() for i, fields in ids.items()
            if not rule_names.variant_of(i, ids)}


def left_out_differences(stated: dict[str, dict[str, str]], translated: dict[str, dict]) -> list[str]:
    """Where the points a rule leaves out differ between the `Stated` modules and the tables
    BRANCH_CUTS and EXCLUDED_POINTS (`translated`: legacy id -> translated rule)."""
    out = []
    for legacy in sorted(stated.keys() | translated.keys()):
        if legacy not in stated:
            out.append(f"{legacy}: in BRANCH_CUTS or EXCLUDED_POINTS, but not stated")
            continue
        for key, field in LEFT_OUT.items():
            es = translated.get(legacy, {}).get(key)
            want = "[" + ", ".join(" ".join(lean_expr(e).split()) for e in es) + "]" if es else None
            have = stated[legacy].get(field)
            if have != want:
                out.append(f"{legacy}: {field} is {have or 'empty'}, the tables give {want or 'none'}")
    return out


def check_left_out() -> list[str]:
    lists = load_tsv_index(ROOT / "data" / "rubi-rules.tsv")
    release = load_tsv_index(ROOT / "data" / "rubi-release-rules.tsv")
    texts = (p.read_text(encoding="utf-8") for p in (ROOT / "OSR" / "Rubi").rglob("Stated*.lean"))
    translated = {}
    for legacy in BRANCH_CUTS.keys() | EXCLUDED_POINTS.keys():
        path, n = legacy.split(":", 1)[1].rsplit(":", 1)
        index = release if legacy.startswith("rubi@") else lists
        src = index.get((path, int(n))) or index[(path.removesuffix(".m"), int(n))]
        translated[legacy] = translate_rule(src[1:], legacy)
    return left_out_differences(stated_left_out(texts), translated)


def proved_over_reals(rows) -> set[str]:
    """The ids of the layout rows whose module of proofs proves the rule over ℝ, for all exponents."""
    modules = collections.defaultdict(set)
    for i, _, _, module, decl, _ in rows:
        modules[module].add((i, decl.rpartition(".")[2]))
    out = set()
    for module, rules in modules.items():
        path = ROOT / (module.replace(".", "/") + ".lean")
        proved = set(re.findall(r"^theorem (\w+)_holds_real(?:_with_heads)?\b",
                                path.read_text(encoding="utf-8"), re.M)) if path.exists() else set()
        out |= {i for i, name in rules if name in proved}
    return out


def variants_without_row(layout_ids, proved=frozenset(), empty=None, special=frozenset()) -> list[str]:
    """The variants of a rule with a real row in data/no-instance.tsv that
    have no such row themselves: the status page would call them unproved over ℝ.
    If one variant of the rule is proved over ℝ, the status page counts that proof,
    so none of them needs a row.  `special` are the variants that cover only a special
    case over ℝ (data/special-case-variants.tsv): they don't count, proved or not."""
    empty = REAL_EMPTY if empty is None else empty
    rule = {i: rule_names.variant_of(i, empty) for i in layout_ids if i not in empty and i not in special}
    done = {rule[i] for i in proved if i in rule}
    return sorted(i for i, r in rule.items() if r and r not in done)
