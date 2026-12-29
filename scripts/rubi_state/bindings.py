"""Flatten Rubi local bindings and find functions of the integration variable."""

from __future__ import annotations

import rubi_readings

from .boolean_tests import CondState, cnf, contains_head
from .config import Unsupported
from .range_data import MARKER
from .symbols import POLY_TESTS
from .terms import Ctx, is_pattern_atom, is_x, subst_term, vname


def flatten_locals(R, ctx: Ctx, extra: list, pending: list):
    """Core v2: substitute the locals of With and Module anywhere in the result; a local bound to
    a residual integral becomes a marker (one shared hole); Condition only at the top."""

    def flat(t, top: bool):
        if not isinstance(t, list) or not t:
            return t
        h = t[0]
        if h in ("With", "Module") and len(t) == 3:
            sets = t[1][1:] if isinstance(t[1], list) and t[1][0] == "List" else None
            if sets is None or not all(isinstance(z, list) and z[0] == "Set" and len(z) == 3
                                       and isinstance(z[1], str) for z in sets):
                raise Unsupported(h, f"{h} with uninitialized locals")
            env = {}
            for z in sets:
                val = flat(z[2], False)
                if isinstance(val, list) and val and val[0] in ("Int", "IntHide"):
                    m = f"{MARKER}L{len(pending) + 1}"
                    pending.append((m, val))
                    env[vname(z[1])] = m
                elif contains_head(val, {"Int", "IntHide", "Unintegrable", "Subst"}):
                    raise Unsupported(h, f"a {h} local bound to a term containing an integral")
                else:
                    env[vname(z[1])] = val
            ctx.with_used = True
            return flat(subst_term(t[2], env), top)
        if h == "Condition" and len(t) == 3:
            if not top:
                raise Unsupported("Condition", "a condition below the top of the result")
            extra.append(t[2])
            return flat(t[1], top)
        if h in ("Block", "CompoundExpression"):
            raise Unsupported(h)
        return [h] + [flat(a, False) for a in t[1:]]

    return flat(R, True)


# Helpers that read their first arguments as functions of x (binder heads): a wildcard under them
# says nothing about whether it is a number.
X_BINDERS = {"Expon", "Exponent", "Coeff", "Coefficient", "PolynomialQuotient",
             "PolynomialRemainder", "D"}


NUMBER_BINDERS = X_BINDERS - {"PolynomialQuotient", "PolynomialRemainder", "D"}  # their values: numbers


def strip_binders(t, binders=X_BINDERS):
    if isinstance(t, list) and t:
        if isinstance(t[0], str) and t[0] in binders:
            # only Coeff's index k is a value
            return ["List"] + ([strip_binders(t[3], binders)]
                               if t[0] in ("Coeff", "Coefficient") and len(t) > 3 else [])
        return [strip_binders(a, binders) for a in t]
    return t


def find_funcs(P, constraints, ctx: Ctx) -> set:
    """Core v2: the wildcards of the pattern read as function metavariables: no FreeQ, not read
    as a polynomial, and in no numeric condition (a numeric condition only holds for numbers)."""
    names = set(pattern_atoms(P, {}))

    def heads(t):
        if isinstance(t, list):
            if isinstance(t[0], str) and is_pattern_atom(t[0]):
                names.add(vname(t[0]))
            for z in t[1:]:
                heads(z)
    heads(P)
    cand = names - ctx.freeq - set(ctx.linear) - {ctx.x}
    numeric, moving = set(), set()  # moving: under FreeQ of a compound term, so of x on its own
    # The clauses as stated: one with a test that is read as satisfied (EqQ[u, 1] || MatchQ[u, …])
    # is dropped and constrains nothing.
    st = CondState()
    st.v2 = True
    st.numerical_checks = ctx.numerical_checks
    for clause in cnf(constraints, st):
        for h, *a in clause:
            if h in ("PolyQ", "NotPolyQ", "ConstQ", "RationalFunctionQ", "NotRationalFunctionQ") or h in rubi_readings.PREDICATES:
                moving |= atoms(a, set())
                continue
            if h in ("EqQ", "NeQ") and ctx.x in atoms(strip_binders(a, NUMBER_BINDERS), set()):
                continue  # a comparison of functions of x
            numeric.update(atoms(strip_binders(a), set()))
    return (cand - numeric) | (cand & moving)


def atoms(t, out: set) -> set:
    if isinstance(t, list):
        for z in t:
            atoms(z, out)
    elif isinstance(t, str):
        out.add(vname(t))
    return out


def pattern_atoms(t, out: dict) -> dict:
    """The pattern atoms of t (`v_`, `v.`, `v_.`, `x_symbol`), by variable name."""
    if isinstance(t, list):
        for z in t[1:]:
            pattern_atoms(z, out)
    elif is_pattern_atom(t):
        out.setdefault(vname(t), set()).add(t)
    return out


def linear_variables(P, constraints: list, R, ctx: Ctx) -> list:
    """Second batch: a top-level LinearQ[v, x] (or LinearQ[{u, v, …}, x]) on a wildcard `v_` of
    the pattern.

    Rubi's LinearQ[v, x] is PolyQ[v, x, 1]: v is a polynomial in x of degree 1 whose coefficient
    of x is nonzero. Every such v has the value v0 + v1 x with v0, v1 free of x and v1 ≠ 0, and
    the integrand and the result depend on v only through its value, so v is read as
    v0 + v1 x with two new independent metavariables and the condition v1 ≠ 0 (read on values,
    as NeQ is). Returns the constraints without the LinearQ tests, with the new ones."""
    x = ctx.x
    freeq = set()
    for c in constraints:
        if isinstance(c, list) and c and c[0] == "FreeQ":
            vs = c[1][1:] if isinstance(c[1], list) and c[1][0] == "List" else [c[1]]
            freeq |= {vname(v) for v in vs if isinstance(v, str)}
    ctx.freeq = set(freeq)
    pats = pattern_atoms(P, {})
    used = atoms([P, constraints, R], set())
    out, extra = [], []
    for c in constraints:
        head = c[0] if isinstance(c, list) and c else None
        if not (head in POLY_TESTS and len(c) == 3 and is_x(c[2], ctx)):
            out.append(c)
            continue
        degree = POLY_TESTS[head]
        vs = c[1][1:] if isinstance(c[1], list) and c[1][0] == "List" else [c[1]]
        if not all(isinstance(v, str) for v in vs):
            raise Unsupported(head, f"{head} of a compound term")
        for v in vs:
            n = vname(v)
            # a wildcard of the pattern standing for any expression: `v_`, no default, no head
            if pats.get(n) != {n + "_"} or n in freeq or n in ctx.linear or n == x:
                raise Unsupported(head, f"{head} of a term that is not a plain wildcard")
            k = 0
            while True:
                cs = [f"{n}{'' if k == 0 else k}{i}" for i in range(degree + 1)]
                if not used & set(cs):
                    break
                k += 1
            used |= set(cs)
            ctx.linear[n] = cs
            extra += [["FreeQ", ["List"] + cs, x], ["NeQ", cs[degree], 0]]
            if head == "QuadraticQ":
                # not a monomial c x^2: Not[Coefficient[v, x, 0] === 0 && Coefficient[v, x, 1] === 0]
                extra.append(["Or", ["NeQ", cs[0], 0], ["NeQ", cs[1], 0]])
        ctx.features.add(head)
    return out + extra


def subst_pattern(t, v: str, e):
    """Replace the pattern atom `v_` in t."""
    if isinstance(t, list):
        return [t[0]] + [subst_pattern(a, v, e) for a in t[1:]]
    return e if t == v + "_" else t


def tied_variables(P, constraints: list, R, ctx: Ctx):
    """EqQ[v, e] on a wildcard `v_` of the pattern, with e in the variables that LinearQ reads: v is
    then e, as a function of x, so it is replaced by e and the condition is dropped.  (Read as a
    number independent of x, v would contradict the condition that the coefficient of x in e is
    not 0.)  Returns the pattern, constraints and result without such v, and [(v, e, condition)]."""
    pats, tied = pattern_atoms(P, {}), []

    def side(v, e) -> bool:
        return (isinstance(v, str) and pats.get(vname(v)) == {vname(v) + "_"}
                and vname(v) not in ctx.freeq | set(ctx.linear) | {ctx.x}
                and bool({vname(a) for a in atoms(e, set())} & set(ctx.linear)))

    for c in constraints:
        if not (isinstance(c, list) and len(c) == 3 and c[0] == "EqQ"):
            continue
        for v, e in ((c[1], c[2]), (c[2], c[1])):
            if side(v, e) and vname(v) not in {t[0] for t in tied}:
                tied.append((vname(v), e, c))
                break
    constraints = [c for c in constraints if not any(c is t[2] for t in tied)]
    for v, e, _ in tied:
        constraints = [subst_term(k, {v: e}) for k in constraints]
        P, R = subst_pattern(P, v, e), subst_term(R, {v: e})
    return P, constraints, R, tied
