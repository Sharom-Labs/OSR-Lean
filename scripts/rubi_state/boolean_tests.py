"""Lower Rubi Boolean tests to a conjunction of clauses."""

from __future__ import annotations

import rubi_readings

from .config import MAX_CLAUSES, MAX_REDUCED, Unsupported
from .symbols import FORM_TESTS, GUARDS, HEURISTIC, INTEGRABILITY, OPTIONS
from .terms import is_pattern_atom, vname

# -------------------------------------------------------------- conditions

NEGATE = {"EqQ": "NeQ", "NeQ": "EqQ", "LtQ": "GeQ", "GtQ": "LeQ", "GeQ": "LtQ", "LeQ": "GtQ",
          "IntegerQ": "NotIntegerQ", "NotIntegerQ": "IntegerQ", "PosQ": "NotPosQ", "NotPosQ": "PosQ",
          "NegQ": "NotNegQ", "NotNegQ": "NegQ"}
ALIASES = {"Greater": "GtQ", "Less": "LtQ", "GreaterEqual": "GeQ", "LessEqual": "LeQ",
           "Equal": "EqQ", "Unequal": "NeQ"}
LITERALS = {"EqQ", "NeQ", "GtQ", "LtQ", "GeQ", "LeQ", "IntegerQ", "NotIntegerQ", "RationalQ",
            "PosQ", "NegQ", "NotPosQ", "NotNegQ", "Defined", "OffCut"}


def contains_head(t, heads) -> bool:
    if isinstance(t, list):
        return t[0] in heads or any(contains_head(a, heads) for a in t[1:])
    return isinstance(t, str) and t in heads


def count_symbol(t, name: str) -> int:
    if isinstance(t, list):
        return sum(count_symbol(a, name) for a in t[1:])
    return 1 if isinstance(t, str) and vname(t) == name and not is_pattern_atom(t) else 0


def is_heuristic(c) -> bool:
    return isinstance(c, list) and (c[0] in HEURISTIC or contains_head(c, {"LeafCount"}))


class CondState:
    def __init__(self):
        self.independent: set[str] = set()
        self.heuristics: list = []
        self.numeric_vars: set[str] = set()
        self.signs = False
        self.numerical_checks = False
        self.undecided: list = []
        self.options: list = []
        self.form_tests: list = []
        self.v2 = False
        self.syntactic: list = []
        self.integrability: list = []
        self.inlined: list = []


def reduced(clauses: list) -> list:
    """The clauses without repeated literals, without those that hold for all numbers, and without
    those another clause implies."""
    def opposite(l):
        if l[0] in ("GtQ", "LtQ", "GeQ", "LeQ", "RationalQ"):  # false, both of them, on some values
            return None
        return [NEGATE[l[0]], *l[1:]] if l[0] in NEGATE else None
    sets_: list[dict] = []
    for cl in clauses:
        lits = {repr(l): l for l in cl}
        if not any(repr(opposite(l)) in lits for l in cl):
            sets_.append(lits)
    out: list[dict] = []
    for cl in sorted(sets_, key=len):
        if not any(o.keys() <= cl.keys() for o in out):
            out.append(cl)
    keep = [cl for cl in sets_ if any(cl is o for o in out)]
    return [list(cl.values()) for cl in keep]


def cnf(constraints, st: CondState):
    """Constraints -> clauses of literals [head, args...] (conjunctive normal form)."""

    def lit_vars(a):
        out = set()

        def walk(t):
            if isinstance(t, list):
                for z in t[1:]:
                    walk(z)
            elif isinstance(t, str) and not t[0].isdigit():
                out.add(vname(t))
        walk(a)
        return out

    def norm(c, neg=False, top=True):
        if not isinstance(c, list) or not c:
            if c == "True":
                return [] if not neg else [[]]
            if c == "False":
                return [[]] if not neg else []
            raise Unsupported(str(c), "a condition that is not a predicate")
        h, a = c[0], c[1:]
        h = ALIASES.get(h, h)
        if is_heuristic(c):
            st.heuristics.append(c)
            return []  # read as satisfied, whatever its polarity
        if h in FORM_TESTS:
            st.form_tests.append(c)
            return []  # read as satisfied, whatever its polarity
        if h == "TrueQ" and len(a) == 1 and a[0] in OPTIONS:
            st.options.append(c)
            return []  # a user option: read as satisfied, whatever its polarity
        if st.v2 and h in GUARDS:
            st.syntactic.append(c)
            return []
        if st.v2 and h in INTEGRABILITY:
            st.integrability.append(c)
            return []  # a guard: read as satisfied, whatever its polarity
        if h == "AboveQ":  # PosQ[u] is AboveQ[u, 0], NegQ[u] is AboveQ[0, u]
            st.undecided.append(["PosQ" if a[1] == 0 else "NegQ", *a])
        if st.numerical_checks and h == "RationalFunctionQ" and len(a) == 2:
            return [[["NotRationalFunctionQ" if neg else h, *a]]]
        if st.numerical_checks and h == "PiecewiseLinearQ" and len(a) > 2:
            return norm(["And", *[[h, f, a[-1]] for f in a[:-1]]], neg, top)
        if st.v2 and (h == "ConstQ" or h in rubi_readings.PREDICATES) and not neg:
            return [[c]]
        if st.v2 and h in ("PolyQ", "PolynomialQ"):
            if neg and st.numerical_checks and len(a) == 2:
                return [[["NotPolyQ", *a]]]
            if neg:
                raise Unsupported(h, f"Not[{h}]")
            if h == "PolyQ" and len(a) == 3 and top:
                # inlined from data/vendor/rubi/IntegrationUtilityFunctions.m:
                # PolyQ[u, x, n] := PolyQ[u, x] && EqQ[Exponent[u, x], n] && NeQ[Coefficient[u, x, n], 0]
                st.inlined.append(c)
                return [[["PolyQ", a[0], a[1]]], [["EqQ", ["Expon", a[0], a[1]], a[2]]],
                        [["NeQ", ["Coeff", a[0], a[1], a[2]], 0]]]
            if len(a) != 2:
                raise Unsupported(h, f"{h} with {len(a)} arguments")
            return [[["PolyQ", a[0], a[1]]]]
        if h in {"LtQ", "LeQ", "GtQ", "GeQ"} and len(a) == 3:
            return norm(["And", [h, a[0], a[1]], [h, a[1], a[2]]], neg, top)
        if st.numerical_checks and h in ("EqQ", "NeQ") and len(a) == 1:
            return norm([h, a[0], 0], neg, top)
        if h in ("EqQ", "NeQ", "GtQ", "LtQ", "GeQ", "LeQ", "IGtQ", "ILtQ", "IGeQ", "ILeQ") and len(a) != 2:
            raise Unsupported(h, f"{h} with {len(a)} arguments")
        if h == "Not":
            if len(a) != 1:
                raise Unsupported("Not")
            return norm(a[0], not neg, False)
        if h == "FreeQ":
            if not top or neg:
                raise Unsupported("FreeQ", "FreeQ under Or or Not")
            vs = a[0][1:] if isinstance(a[0], list) and a[0][0] == "List" else [a[0]]
            if not all(isinstance(v, str) for v in vs):
                if not st.v2:
                    raise Unsupported("FreeQ", "FreeQ of a compound term")
                st.independent.update(vname(v) for v in vs if isinstance(v, str))
                return [[["ConstQ", v]] for v in vs if not isinstance(v, str)]
            st.independent.update(vname(v) for v in vs)
            return []
        if h not in ("And", "Or", "Not"):
            for z in a:
                st.numeric_vars |= lit_vars(z)
        if h == "IGtQ":
            return norm(["And", ["IntegerQ", a[0]], ["GtQ", a[0], a[1]]], neg, top)
        if h == "ILtQ":
            return norm(["And", ["IntegerQ", a[0]], ["LtQ", a[0], a[1]]], neg, top)
        if h == "IGeQ":
            return norm(["And", ["IntegerQ", a[0]], ["GeQ", a[0], a[1]]], neg, top)
        if h == "ILeQ":
            return norm(["And", ["IntegerQ", a[0]], ["LeQ", a[0], a[1]]], neg, top)
        if h == "IntegersQ" or (h == "IntegerQ" and len(a) != 1):
            return norm(["And"] + [["IntegerQ", z] for z in a], neg, top)
        if h == "RationalQ" and len(a) != 1:
            return norm(["And"] + [["RationalQ", z] for z in a], neg, top)
        if h == "FractionQ":
            return norm(["And"] + [x for z in a for x in (["RationalQ", z], ["Not", ["IntegerQ", z]])], neg, top)
        if h == "HalfIntegerQ":
            return norm(["And"] + [x for z in a for x in
                                   (["IntegerQ", ["Multiply", 2, z]], ["Not", ["IntegerQ", z]])], neg, top)
        if h in ("And", "Or"):
            if (h == "And") != neg:
                return [cl for z in a for cl in norm(z, neg, top and not neg)]
            acc = [[]]
            for z in a:
                acc = [x + y for x in acc for y in norm(z, neg, False)]
                if len(acc) > MAX_CLAUSES:
                    acc = reduced(acc)
                if len(acc) > MAX_REDUCED:
                    raise Unsupported("Or", "a condition whose normal form is too large")
            return acc
        if h in LITERALS and len(a) in (1, 2):
            if h in ("PosQ", "NegQ"):
                st.signs = True
            if h in ("PosQ", "NegQ") or (neg and h in ("GtQ", "LtQ", "GeQ", "LeQ")):
                st.undecided.append(["Not", c] if neg else c)
            if neg:
                if h == "RationalQ":
                    if st.v2:
                        return [[["NotRationalQ"] + list(a)]]
                    raise Unsupported("Not[RationalQ]", "an irrationality condition")
                return [[[NEGATE[h]] + list(a)]]
            return [[[h] + list(a)]]
        raise Unsupported(h, f"the predicate {h}")

    clauses = []
    for con in constraints:
        clauses += norm(con)
    return clauses
