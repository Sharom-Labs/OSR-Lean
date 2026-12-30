"""Translate the pattern, conditions and result of one Rubi rule."""

from __future__ import annotations

import rubi_readings
import rubi_shapes
import status_inventory as si

from .bindings import atoms, find_funcs, flatten_locals, linear_variables, tied_variables
from .boolean_tests import CondState, cnf, contains_head, count_symbol
from .condition_terms import check_polynomials, check_total, clause_conds
from .config import Unsupported
from .convert_terms import conv
from .expressions import (_uses_fn, closed_value, cond_exprs, cond_vars, exponent_vars, expr_heads,
                          expr_ops, expr_vars, fn_at, fractional_exponents, subterms)
from .lean_terms import ff
from .symbols import HEADS
from .terms import Ctx, _add, _mul, subst_term, vname


def translate(pattern: str, conditions: str, result: str, v2: bool = False,
              shapes: bool = False, earlier: tuple | None = None, nonzero: bool = False,
              readings: str = "", tests: bool = True, numerical_checks: bool = False, *, pattern_domain: bool = True) -> dict:
    """One rule of the vendored lists -> rule data, or Unsupported.  With `v2`, the core v2
    readings (docs/core-v2.md) are used as well; with `shapes`, also those of Rubi's structural
    tests (scripts/rubi_shapes.py), and with `readings`, the rule's legacy id, those of
    scripts/rubi_readings.py.  Every rule gets the conditions of `rubi_shapes.nonzero`
    (`nonzero`, set here), and `earlier`, its `case_condition`.  (The older rules that were
    proved without these conditions keep their stronger statements: scripts/nonzero.)

    `pattern_domain=False` (core v2) states the algebra on its full domain, without
    adding nonzero/one restrictions due only to Mathematica pattern canonicalization.

    `numerical_checks` defers the static totality, polynomial and rationality
    checks to an evaluator of an actual sample; it is not for generating rules.
    """
    P = si.parse_full_form(pattern)
    C = si.parse_full_form(conditions)
    R = si.parse_full_form(result)
    if not (isinstance(P, list) and P[0] == "Int" and len(P) == 3 and isinstance(P[2], str)):
        raise Unsupported("pattern", "the pattern is not Int[F, x]")
    x = vname(P[2])
    ctx = Ctx(x)
    ctx.v2 = v2
    ctx.used = atoms([P, C, R], set())
    st = CondState()
    st.v2 = v2
    ctx.numerical_checks = st.numerical_checks = numerical_checks
    constraints = list(C[1:]) if isinstance(C, list) and C and C[0] == "List" else [C]
    rubi_constraints = constraints
    shaped = (rubi_readings.apply(P, constraints, R, x, Unsupported, readings, tests) if readings
              else rubi_shapes.apply(P, constraints, R, x, Unsupported) if shapes else None)
    ctx.agree = bool(readings)
    if shaped:
        ctx.shapes = True
        P, constraints, R = shaped.P, shaped.cs, shaped.R
        ctx.with_used = shaped.with_used
        ctx.used |= shaped.used
    rubi_pattern, conditions_nz, nonzero_notes = si.parse_full_form(pattern), [], []
    constraints = linear_variables(P, constraints, R, ctx)
    P, constraints, R, tied = tied_variables(P, constraints, R, ctx)
    # With[{q = e, …}, body] and Condition[body, c] in the result
    extra = []
    pending: list = []
    if v2:
        ctx.funcs = find_funcs(P, constraints, ctx)
        if shaped:
            ctx.funcs |= shaped.functions | shaped.witnesses
    if (nonzero and pattern_domain) or not v2:
        conditions_nz, nonzero_notes = rubi_shapes.nonzero(rubi_pattern, P, constraints, R, x,
                                                           ctx.funcs, ctx.linear)
        if numerical_checks:
            # Mathematica cannot bind a required summand to zero after
            # canonicalization, but the printed algebra can explicitly ask
            # for zero. Compare on that fibre without claiming a Rubi match.
            def contradicts(c):
                _, v, n = c
                return isinstance(v, str) and (['EqQ', v, n] in constraints or
                                               ['EqQ', n, v] in constraints)
            st.syntactic.extend(c for c in conditions_nz if contradicts(c))
            conditions_nz = [c for c in conditions_nz if not contradicts(c)]
        constraints = constraints + conditions_nz
    if earlier:
        constraints = constraints + [si.parse_full_form(earlier[0])]
    if v2:
        R = flatten_locals(R, ctx, extra, pending)
    while not v2 and isinstance(R, list) and R and R[0] in ("With", "Condition"):
        if R[0] == "Condition":
            extra.append(R[2])
            R = R[1]
            continue
        sets = R[1][1:] if isinstance(R[1], list) and R[1][0] == "List" else None
        if sets is None or not all(isinstance(s, list) and s[0] == "Set" and len(s) == 3 for s in sets):
            raise Unsupported("With", "With with uninitialized locals")
        env = {vname(s[1]): s[2] for s in sets}
        for k, v in env.items():
            if contains_head(v, {"Int", "IntHide", "Unintegrable", "Subst"}) and count_symbol(R[2], k) > 1:
                what = "IntHide" if contains_head(v, {"IntHide"}) else "With"
                raise Unsupported(what, "an antiderivative bound by With and used more than once, "
                                  "which v1 residual integrals cannot share")
        R = subst_term(R[2], env)
        extra = [subst_term(c, env) for c in extra]
        ctx.with_used = True
    if contains_head(R, {"With", "Module", "Block"}):
        raise Unsupported("Module" if contains_head(R, {"Module"}) else "With", "a local constant below the top")
    body = conv(P[1], ctx, False)
    for m, val in pending:
        # a local bound to a residual integral: one hole, shared by every use
        if not (len(val) == 3 and isinstance(val[2], str) and vname(val[2]) == x):
            raise Unsupported("IntHide", "a local bound to an integral in another variable")
        inner = ctx.sub()
        h = conv(val[1], inner, False)
        ctx.helpers |= inner.helpers
        ctx.roots |= inner.roots
        ctx.markers[m] = ctx.hole(h)[1]
    clauses = cnf(constraints + extra, st)
    if st.options:
        ctx.features.add("option")
    if st.form_tests:
        ctx.features.add("form test")
    conds = [cond for cl in clauses for cond in clause_conds(cl, ctx)]
    res = conv(R, ctx, True)
    conds += [("int", ("fn", name, [arg])) for name, arg in ctx.integer_parts.values()]
    # independence
    indep = set(st.independent) - {x}
    declared_by_freeq = set(indep)
    body_vars = expr_vars(body)
    # Following the earlier transcriptions, every metavariable of the pattern is
    # independent of x: a variable with conditions because they only hold for
    # numbers, any other one as a restriction of the rule to its instances free
    # of x (recorded in a finding).
    numeric_extra = sorted((st.numeric_vars & set(body_vars)) - indep - {x})
    indep |= set(numeric_extra)
    eq_extra = sorted(v for v in body_vars if v != x and v not in indep)
    indep |= set(eq_extra)
    # A name of the FreeQ list that the pattern does not bind is left out if nothing uses it (C in
    # 1.2.1.7 #34, #37); if something does, the rule has no reading.
    unbound = sorted(v for v in indep if v not in body_vars)
    holes_vars = {v for _, e in ctx.holes + ctx.substs for v in expr_vars(e)}
    for v in unbound:
        if v in expr_vars(res) or v in holes_vars or any(v in cond_vars(c) for c in conds):
            raise Unsupported("unbound symbol", f"the rule uses {v}, which the pattern does not bind")
    indep -= set(unbound)
    for c in conds:
        for v in cond_vars(c):
            if v not in indep:
                raise Unsupported("condition", f"a condition on {v}, which is not a free parameter")
    holes = [h for h, _ in ctx.holes]
    for v in expr_vars(res):
        if v != x and v not in body_vars and v not in holes:
            raise Unsupported("unbound symbol", f"the result names {v}, which the pattern does not bind")
    shared = False
    for i, (_, H) in enumerate(ctx.holes):
        for v in expr_vars(H):
            if v in holes[:i]:
                shared = True
            elif v != x and v not in indep:
                raise Unsupported("unbound symbol", f"a residual integrand names {v}")
    for _, g in ctx.substs:
        for v in expr_vars(g):
            if v != x and v not in indep:
                raise Unsupported("unbound symbol", f"a substitution names {v}")
    if x in holes:
        raise Unsupported("hole name")
    for h in holes:
        if h in body_vars:
            raise Unsupported("hole name", f"the pattern uses the name {h}")
    shape = "antideriv" if not holes else ("antiderivSubst" if ctx.substs else "antiderivRec")
    if shared:
        if ctx.substs:
            raise Unsupported("Subst", "a substitution together with shared residual integrals")
        shape = "antiderivShared"
    if v2:
        if not numerical_checks:
            check_total(conds, x)
            check_polynomials(conds, [res] + [H for _, H in ctx.holes] + [g for _, g in ctx.substs], x)
        for h, _ in ctx.substs:
            if not numerical_checks and fn_at(dict(ctx.holes)[h], x, shaped.functions if shaped else ()):
                raise Unsupported("Subst", "a wildcard that may depend on x inside a substituted "
                                  "integral (RUBI's rule has no FreeQ test for it)")
        if not numerical_checks:
            check_rational(conds, [res] + [H for _, H in ctx.holes] + [g for _, g in ctx.substs])
    # optional wildcards, in pattern order
    optional = []

    def collect_opt(t):
        if isinstance(t, list):
            for z in t[1:]:
                collect_opt(z)
        elif isinstance(t, str) and t.endswith(".") and vname(t) not in optional:
            optional.append(vname(t))
    collect_opt(P[1])
    ops = set()
    for e in [body, res] + [H for _, H in ctx.holes] + [g for _, g in ctx.substs]:
        expr_ops(e, ops)
    for c in conds:
        for e in cond_exprs(c):
            expr_ops(e, ops)
    heads: set = set()
    for e in [body, res] + [H for _, H in ctx.holes] + [g for _, g in ctx.substs] + [
            e for c in conds for e in cond_exprs(c)]:
        expr_heads(e, heads)
    head_order = list(HEADS)
    if numerical_checks:
        # Audit-only operations have no exported head or Lean semantics.
        heads = {h for h in heads if not h.startswith("audit#") and
                 h not in ("rubi1#RationalFunctionQ", "rubi1#DifferentFunctions")}

    heads_used = sorted(heads, key=head_order.index)
    if v2 and not nonzero:
        return translate(pattern, conditions, result, v2, shapes, earlier, nonzero=True, readings=readings,
                         tests=tests, numerical_checks=numerical_checks, pattern_domain=pattern_domain)
    domains = [d for d in ("real", "complex") if all(d in HEADS[h][2] for h in heads_used)]
    if not domains:
        raise Unsupported("domains", "heads with no domain in common: " + ", ".join(heads_used))
    funcs_used = sorted(f for f in ctx.funcs if any(
        _uses_fn(e, f) for e in [body, res] + [H for _, H in ctx.holes]
        + [e for c in conds for e in cond_exprs(c)]))
    frac = sorted(set(fractional_exponents(body, [])))
    nint_exp = sorted({v for cl in clauses for lit in cl if lit[0] == "NotIntegerQ"
                       for v in expr_vars(conv(lit[1], ctx.sub(), False))} & exponent_vars(body, set()))
    independent = [v for v in body_vars if v in indep and v != x]
    return {
        "x": x, "body": body, "result": res, "integrals": ctx.holes, "substs": ctx.substs,
        "conditions": conds, "independent": independent, "shape": shape,
        "numeric_independent": [v for v in numeric_extra if v in body_vars],
        "eq_independent": eq_extra, "unbound": unbound, "optional": optional, "helpers": sorted(ctx.helpers),
        "roots": sorted(ctx.roots), "with": ctx.with_used,
        "heuristics": st.heuristics, "signs": st.signs, "undecided": st.undecided,
        "options": st.options, "form_tests": st.form_tests, "linear": dict(ctx.linear), "tied": tied,
        "features": sorted(ctx.features),
        "conditions_text": "; ".join(si.full_form_text(c) if hasattr(si, "full_form_text") else ff(c)
                                     for c in rubi_constraints if not (isinstance(c, list) and c[0] == "FreeQ")),
        "fractional": frac, "nint_exponents": nint_exp,
        "uses_nint": any(lit[0] == "NotIntegerQ" for cl in clauses for lit in cl),
        "uses_rat": any(lit[0] == "RationalQ" for cl in clauses for lit in cl),
        "v2": v2, "heads": heads_used, "domains": domains,
        "funcs": [f for f in funcs_used if not (shaped and f in shaped.witnesses)],
        "shapes": (shaped.notes if shaped else []) + nonzero_notes + ([earlier[1]] if earlier else []),
        "pattern_conditions": conditions_nz,
        "integer_parts": list(ctx.integer_parts.values()),
        "syntactic": st.syntactic, "integrability": st.integrability, "inlined": st.inlined, "expansions": sorted(ctx.expansions), "shared": shared,
    }


def check_rational(conds: list, terms: list) -> None:
    """Numerator[u] and Denominator[u] have a meaning only where u is rational, so a rule whose
    result names one must have conditions that make u rational; otherwise its result would be
    undefined on instances RUBI applies it to."""
    fraction = ("rubi1#Denominator", "rubi1#Numerator")
    exact, single = [], set()
    for c in conds:
        if c[0] in ("rat", "int"):
            exact.append(c[1])
        if c[0] != "or":  # a condition on Denominator[u] holds only where that is defined
            exact += [t[2][0] for e in cond_exprs(c) for t in subterms(e)
                      if t[0] == "head" and t[1] in fraction]

    def invertible(e, v) -> bool:
        """e, with rational constants, determines v rationally (v occurs once)."""
        if e == ("var", v):
            return True
        if e[0] == "app2" and e[1] in ("add", "mul"):
            for a, b in ((e[2], e[3]), (e[3], e[2])):
                if v in expr_vars(a) and v not in expr_vars(b):
                    k = closed_value(b)
                    return (k is not None and (e[1] == "add" or k != 0)
                            or e[1] == "add" and rational(b)) and invertible(a, v)
        return e[0] == "pow" and closed_value(e[2]) == -1 and invertible(e[1], v)

    def rational(e) -> bool:
        if e in exact or closed_value(e) is not None:
            return True
        if e[0] == "var":
            return e[1] in single
        if e[0] == "app2" and e[1] in ("add", "mul"):
            return rational(e[2]) and rational(e[3])
        return e[0] == "pow" and closed_value(e[2]) == -1 and rational(e[1])

    grown = True
    while grown:
        known = [e for e in exact] + [
            _add(a, _mul(("int", -1), b)) for c in conds if c[0] == "eq" for a, b in [c[1:]]
            if not ({v for v in expr_vars(a)} & {v for v in expr_vars(b)})]
        new = {v for e in known for v in expr_vars(e) if v not in single and invertible(e, v)}
        grown = bool(new)
        single |= new
    for e in terms:
        for t in subterms(e):
            if t[0] == "head" and t[1] in fraction and not rational(t[2][0]):
                name = t[1].split("#")[1]
                raise Unsupported(name, f"the result has {name}[u], which OSR reads on rational "
                                  "values only, and no condition makes u rational")
