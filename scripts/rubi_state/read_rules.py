"""Choose the first reading that states a rule and apply its recorded range."""

from __future__ import annotations

import functools
import pickle
import re
import rubi_readings
import rubi_shapes
import status_inventory as si
from . import range_data

from .branch_cuts import BRANCH_CUTS
from .config import Unsupported
from .convert_terms import conv
from .cut_terms import UNKNOWN_FACTORS, _JUMPS
from .elliptic_cuts import OUR_ELLIPTIC_PI, _OUR_PI
from .excluded_points import EXCLUDED_POINTS
from .expressions import cond_exprs, expr_heads, expr_vars
from .lean_terms import expr_text, ff
from .range_data import RANGES_PATH
from .rule_translation import translate
from .symbols import EARLIER_RULES, EVALUATED_FIRST, HEADS, POLY_TESTS, PROGRAMS, SPECIAL_FUNCTIONS
from .terms import Ctx


def translate_shapes(src, reason: Unsupported, earlier: tuple | None = None) -> dict:
    """The rule with Rubi's structural tests read as properties, or `reason` if it has none."""
    try:
        return translate(*src, v2=True, shapes=True, earlier=earlier)
    except Unsupported as u:
        raise (u if reason.what in rubi_shapes.READ else reason) from None


def translate_readings(src, legacy: str, reason: Unsupported, earlier: tuple | None = None,
                       tests: bool = True) -> dict:
    """The rule with the readings of scripts/rubi_readings.py, or the reason why it has none."""
    if reason.what in PROGRAMS or reason.what in SPECIAL_FUNCTIONS - {"Binomial", "Factorial"}:
        raise reason
    d = translate(*src, v2=True, shapes=True, earlier=earlier, readings=legacy, tests=tests)
    d["conditions"] = without_repeats(d["conditions"])
    return d


# Where `translate_rule` keeps its results (`remembered.Memory`); `state_rubi_rules.py --check` sets it.
memory = None


def translate_rule(src, legacy: str, rule: str | None = None, tests: bool = True) -> dict:
    """`translate_now`, or what it has found before for the same rule and the same rows of data/condition-ranges.tsv."""
    if memory is None:
        return translate_now(src, legacy, rule, tests)

    def compute() -> bytes:
        try:
            return pickle.dumps((translate_now(src, legacy, rule, tests), None))
        except Unsupported as u:
            return pickle.dumps((None, (u.what, u.detail)))
    ranges = range_data.RANGES.get(rule)
    # Callers change the rule that they get, so each gets its own.
    found, unsupported = pickle.loads(memory.get(("rule", *src, legacy, ranges and (rule, *ranges), tests), compute))
    if unsupported:
        raise Unsupported(*unsupported)
    return found


def translate_now(src, legacy: str, rule: str | None = None, tests: bool = True) -> dict:
    """The rule (pattern, conditions, result) as rule data, with the first readings that state it.
    With `rule`, its id, the tests that data/condition-ranges.tsv names are left out or replaced.
    Without `tests`, the condition that an earlier rule leaves to this one is left out too."""
    if rule in range_data.RANGES:
        return ranged_rule(src, legacy, rule)
    earlier = case_condition(legacy) if tests else None
    try:
        if rubi_readings.key(legacy) in rubi_readings.ANY_ROOT:
            d = translate_readings(src, legacy, Unsupported("Rt"), earlier, tests)
        else:
            d = translate(*src, earlier=earlier)
            if not {legacy} & (EXCLUDED_POINTS.keys() | BRANCH_CUTS.keys() | UNKNOWN_FACTORS):
                return d
            d = translate(*src, v2=True)  # only the core v2 statements leave points out
    except Unsupported:
        try:
            d = translate(*src, v2=True, earlier=earlier)
        except Unsupported as v2:
            try:
                d = translate_shapes(src, v2, earlier)
            except Unsupported as left:
                d = translate_readings(src, legacy, left, earlier, tests)
    rat = [c[1] for c in d["conditions"] if c[0] == "rat"]
    if any(c[0] == "nrat" and c[1] in rat for c in d["conditions"]):
        # 9.1 #7: Not[RationalQ[p]] and RationalQ[Simplify[p]]
        d = translate_readings(src, legacy, Unsupported("RationalQ"), earlier, tests)
    if any(c[0] == "nrat" and ("rat", c[1]) in d["conditions"] for c in d["conditions"]):
        raise Unsupported("RationalQ", "the conditions tell a term from its simplified "
                          "form; read on values they contradict each other")
    if legacy in EXCLUDED_POINTS:
        exclude_points(d, *EXCLUDED_POINTS[legacy])
    if legacy in BRANCH_CUTS:
        leave_out_cuts(d, *BRANCH_CUTS[legacy])
    if legacy in OUR_ELLIPTIC_PI:
        d["shapes"] = d["shapes"] + [f"function: {_OUR_PI}"]
    return d


def without_conditions(e):
    """An expression of RUBI without the tests inside it: `e /; test` is `e`."""
    if not isinstance(e, (list, tuple)):
        return e
    if e and e[0] == "Condition":
        return without_conditions(e[1])
    return type(e)(without_conditions(a) for a in e)


def pred_heads(cs):
    """The predicate heads of conditions, also inside `or`."""
    for c in cs:
        if c[0] == "or":
            yield from pred_heads(c[1:])
        elif c[0] == "pred":
            yield c[1]


NUMBER_TEST = re.compile(r"(EqQ|NeQ|GtQ|LtQ|GeQ|LeQ|IGtQ|ILtQ|IntegerQ|RationalQ)\[|Not\[(IntegerQ|RationalQ)\[")


def two_sides(t: list) -> list:
    """The sides of a comparison of condition-ranges.tsv.  LeQ[a, n, b] would lose b, so it is an error."""
    if len(t) != 3:
        raise ValueError(f"{RANGES_PATH.name}: {t[0]} with {len(t) - 1} arguments; a comparison has two: "
                         "write LeQ[a, n, b] as LeQ[a, n]; LeQ[n, b]")
    return t[1:]


def ranged_rule(src, legacy: str, rule: str) -> dict:
    """The rule with the conditions of its rows in data/condition-ranges.tsv."""
    pattern, conditions, result = src
    added, marked, whole_pattern, dropped, shapes, negative = [], [], False, set(), [], []
    for test, stated, *_ in range_data.RANGES[rule]:
        new = [] if stated == "-" else stated.split("; ")
        if test == "*":
            continue
        if test in ("added", "follows"):
            marked.append((test, stated))
            continue
        if test in ("+", "pattern", "all"):
            added += new
            whole_pattern |= test != "+"
            if test == "all":
                free = [c for c in si.parse_full_form(conditions)[1:] if c[0] == "FreeQ"]
                # A parameter that RUBI only tests as a number is free of x too.
                bound = set(re.findall(r"\b([A-Za-z]\w*)[._]", pattern)) - {"x"}
                # LinearQ[u, x], LinearPairQ[u, v, x], and QuadraticQ[u, x] also say what u is: a polynomial with these coefficients.
                shapes = [c for c in si.parse_full_form(conditions)[1:] if c[0] in (*POLY_TESTS, "LinearPairQ")]
                # PolyQ[Px, x] says that Px is a polynomial of any degree in x: it stays.
                # So does a test that the row states again and that makes a power a polynomial.
                kinds = [c for c in si.parse_full_form(conditions)[1:] if c[0] in ("PolyQ", "PolynomialQ")]
                stated = [si.parse_full_form(t) for t in new]
                divides = kinds or "PolynomialQuotient" in result
                naturals = [["IGtQ", *t[1:]] for c in si.parse_full_form(conditions)[1:] for t in stated
                            if c[0] == "IGtQ" and divides and t[0] == "GtQ" and t[1] == c[1]
                            and ["IntegerQ", t[1]] in stated]
                # Denominator[m] has a meaning only for a rational m: a test that the row states again stays.
                fractions = [t for t in stated if t[0] == "RationalQ" and "Denominator" in result
                             and any(c[0] in ("FractionQ", "RationalQ") and (t[1] in c[1:] or f"Denominator[{ff(t[1])}]" in result)
                                     for c in si.parse_full_form(conditions)[1:])]
                # The degree in PolyQ[Px, x, 2] is a test like the others: the row states what is needed of it.
                kinds = [c[:3] for c in kinds]
                bound -= {n for c in kinds for n in re.findall(r"\b[A-Za-z]\w*\b", ff(c[1]))}
                bound -= {n for c in shapes for n in re.findall(r"\b[A-Za-z]\w*\b", ff(c))}
                tested = {n for c in si.parse_full_form(conditions)[1:]
                          if c[0] != "FreeQ" and not (c[0] == "Not" and c[1][0] == "FreeQ")
                          for n in re.findall(r"\b[A-Za-z]\w*\b", ff(c))}
                known = {n for c in free for n in re.findall(r"\b[A-Za-z]\w*\b", ff(c))}
                # InverseFunctionFreeQ[u, x] and Not[MatchQ[u, form]] are tests of a function u of x.
                known |= {n for c in si.parse_full_form(conditions)[1:]
                          for c in [c[1] if c[0] == "Not" and c[1][0] == "MatchQ" else c]
                          if c[0] in ("InverseFunctionFreeQ", "MatchQ")
                          for n in re.findall(r"\b[A-Za-z]\w*\b", ff(c[1]))}
                # EqQ[u^2 - (1 - 2 I/(I + c x))^2, 0] compares a function u of x with a term in x.
                in_x, others = set(), set()
                for c in si.parse_full_form(conditions)[1:]:
                    names = set(re.findall(r"\b[A-Za-z]\w*\b", ff(c)))
                    if c[0] == "EqQ" and "x" in names:
                        in_x |= names
                    elif c[0] != "FreeQ":
                        others |= names
                known |= in_x - others
                if numbers := sorted(bound & tested - known):
                    free.append(["FreeQ", ["List", *numbers], "x"])
                again = {f"{h}[{', '.join(map(ff, c[1:k]))}]" for c in naturals for h, k in (("IntegerQ", 2), ("GtQ", 3))}
                again |= set(map(ff, fractions))
                added = [t for t in added if t not in again]
                # The remainder of a product with x^m, m < 0, is read as two constants or a polynomial.  Only the
                # reading needs the test of m: it does not stay in the statement unless the row has it.
                if "PolynomialRemainder" in result:
                    negative = [c for c in si.parse_full_form(conditions)[1:] if c[0] == "ILtQ"]
                conditions = ff(["List", *free, *shapes, *kinds, *naturals, *fractions, *negative])
                result = ff(without_conditions(si.parse_full_form(result)))
        elif test in conditions or test in result:
            new = new[0] if len(new) == 1 else f"And[{', '.join(new)}]" if new else "True"
            conditions, result = (t.replace(test, new) for t in (conditions, result))
            dropped |= set(re.findall(r"\b[a-z]\b", test)) if NUMBER_TEST.match(test) else set()
        else:
            raise ValueError(f"{RANGES_PATH.name}: {rule} has no test {test}")
    # A parameter that only a dropped test names as a number is free of x.
    dropped &= set(re.findall(r"\b([A-Za-z]\w*)[._]", pattern)) - {"x"}
    if dropped := sorted(dropped - set(re.findall(r"\b[A-Za-z]\w*\b", conditions))):
        conditions = conditions[:-1] + f", FreeQ[{{{', '.join(dropped)}}}, x]}}"
    d = translate_now((pattern, conditions, result), legacy, tests=not any(r[0] == "all" for r in range_data.RANGES[rule]))
    ctx = Ctx("x")
    ctx.v2, ctx.shapes, ctx.funcs = True, True, function_names([d["body"], d["result"], d["integrals"]])

    def literal(t):
        if t[0] == "Or":
            return functools.reduce(lambda p, q: ("or", p, q), map(literal, t[1:]))
        if t[0] == "IntegerQ":
            return ("int", conv(t[1], ctx, False))
        if t[0] == "RationalQ":
            return ("rat", conv(t[1], ctx, False))
        if t[0] == "Not" and t[1][0] == "IntegerQ":
            return ("nint", conv(t[1][1], ctx, False))
        if t[0] == "Defined":
            return ("defined", conv(t[1], ctx, False))
        if t[0] == "OffCut":  # Condition.offCutComplex
            return ("offCutComplex", conv(t[1], ctx, False))
        if t[0] in ("DefinedNearQ", "OpenDomainQ", "NonconstantQ", "ApartQ", "RewritesQ"):
            return ("pred", rubi_readings.PREDICATES[t[0]], ctx.x, [conv(u, ctx, False) for u in t[1:]], [])
        if t[0] == "ConstQ":  # a term with x that has the same value at every x
            return ("pred", "osr1#constant", ctx.x, [conv(t[1], ctx, False)], [])
        a, b = (conv(u, ctx, False) for u in two_sides(t))
        if t[0] == "AboveQ":  # a > b for terms that contain x
            return ("pred", rubi_readings.PREDICATES["AboveQ"], ctx.x, (a, b), ())
        return {"NeQ": ("ne", a, b), "EqQ": ("eq", a, b), "GtQ": ("gt", a, b), "GeQ": ("ge", a, b),
                "LtQ": ("gt", b, a), "LeQ": ("ge", b, a)}[t[0]]
    if shapes:  # only for the coefficients
        d["conditions"] = []
    elif whole_pattern:
        left_out = [literal(t) for t in d["pattern_conditions"]]
        left_out += [literal([h, *c[1:k]]) for c in negative for h, k in (("IntegerQ", 2), ("LtQ", 3))]
        d["conditions"] = [c for c in d["conditions"] if c not in left_out]
    d["ranged"] = [literal(si.parse_full_form(t)) for t in added]
    # A whole-domain row may replace the implicit integer-part condition with
    # an explicit alternative, e.g. k(m) ∈ ℤ or m ∉ ℤ.
    if whole_pattern:
        def alternatives(c):
            return alternatives(c[1]) + alternatives(c[2]) if c[0] == "or" else [c]
        replaced = [a for c in d["ranged"] if c[0] == "or" for a in alternatives(c)]
        integer_parts = [("int", ("fn", n, [arg])) for n, arg in d["integer_parts"]]
        d["conditions"] = [c for c in d["conditions"] if c not in replaced or c not in integer_parts]
    d["marked"] = {(kind, t): literal(si.parse_full_form(t)) for kind, t in marked}
    d["conditions"] = d["conditions"] + d["ranged"]
    used = set(pred_heads(d["conditions"]))  # not d["heads"]: a replaced condition may have had others
    for e in [d["body"], d["result"]] + [t for _, t in d["integrals"] + d["substs"]] + [
            e for c in d["conditions"] for e in cond_exprs(c)]:
        expr_heads(e, used)
    d["heads"] = sorted(used, key=list(HEADS).index)
    if "'defined'" in str(d["ranged"]) and not d["v2"]:  # Cond.defined is a core v2 construct
        d["v2"], d["heads"] = True, []
    return d


def without_repeats(conditions: list) -> list:
    """The conditions, each once, and each alternative of a condition once."""
    def literals(c):
        return literals(c[1]) + literals(c[2]) if c[0] == "or" else [c]
    out = []
    for c in conditions:
        lits = list({repr(l): l for l in literals(c)}.values())
        for l in lits[1:]:
            lits[0] = ("or", lits[0], l)
        out.append(lits[0])
    return list({repr(c): c for c in out}.values())


def case_condition(legacy: str) -> tuple | None:
    """The condition of EARLIER_RULES or EVALUATED_FIRST, with its finding."""
    if legacy in EARLIER_RULES:
        cond, rule, instances, words = EARLIER_RULES[legacy]
        return cond, (f"earlier rule: RUBI tries {rule} first, and it takes the instances with "
                      f"{instances}; so the statement has the condition {words}.")
    if legacy in EVALUATED_FIRST:
        cond, why, words = EVALUATED_FIRST[legacy]
        return cond, f"evaluation: {why}; so the statement has the condition {words}."
    return None


def function_names(e) -> set[str]:
    """The function metavariables of an expression."""
    if not isinstance(e, (tuple, list)):
        return set()
    return ({e[1]} if e and e[0] == "fn" else set()).union(*map(function_names, e))


def domain_terms(d: dict, terms: list, table: str) -> list:
    """The `terms` (FullForm) of `table`, which name points left out of the rule."""
    ctx = Ctx(d["x"])
    ctx.v2 = True
    ctx.funcs = function_names(d["body"]) | {  # with the constants that a condition gives a value
        f for c in d["conditions"] if c[0] in ("ne", "eq") for f in function_names(c[1:])}
    if not d["v2"]:  # points left out are themselves a core v2 construct
        d["v2"], d["heads"] = True, []
    out = [conv(si.parse_full_form(t), ctx, False) for t in terms]
    for e in out:
        names = set(expr_vars(e))
        if d["x"] not in names or not names - {d["x"]} <= set(d["independent"]):
            raise ValueError(f"{table}: {expr_text(e)} does not fit the rule {d['body']}")
    return out


def leave_out_cuts(d: dict, real: list, complex_: list, why: str, extent: str = _JUMPS) -> None:
    """Leave out branch cuts, in the statement and with a finding."""
    d["off_cut_real"] = domain_terms(d, real, "BRANCH_CUTS")
    d["off_cut_complex"] = domain_terms(d, complex_, "BRANCH_CUTS")
    d["shapes"] = d["shapes"] + [f"branch cut left out: {why}{extent}"]


def exclude_points(d: dict, terms: list, why: str) -> None:
    """Leave out the zeros of `terms` (FullForm), in the statement and with a finding."""
    d["excluded"] = domain_terms(d, terms, "EXCLUDED_POINTS")
    d["shapes"] = d["shapes"] + [f"points left out: {why}"]
