"""Translate condition literals, polynomial identities and domains."""

from __future__ import annotations

import rubi_readings

from .config import Unsupported
from .convert_terms import conv
from .expressions import closed_value, cond_exprs, expr_vars, subterms
from .terms import Ctx, _add, _mul, is_x


def poly_coeffs(e: tuple, x: str) -> list | None:
    """The coefficients of e as a polynomial in x (sums, products, natural powers), or None."""
    if x not in expr_vars(e):
        return [e]
    k = e[0]
    if k == "var":
        return [("int", 0), ("int", 1)]
    if k == "app2" and e[1] in ("add", "mul"):
        a, b = poly_coeffs(e[2], x), poly_coeffs(e[3], x)
        if a is None or b is None:
            return None
        if e[1] == "add":
            n = max(len(a), len(b))
            a, b = a + [("int", 0)] * (n - len(a)), b + [("int", 0)] * (n - len(b))
            return [_add(p, q) for p, q in zip(a, b)]
        return _poly_mul(a, b)
    if k == "pow" and e[2][0] == "int" and e[2][1] >= 0:
        out = [("int", 1)]
        for _ in range(e[2][1]):
            out = _poly_mul(out, poly_coeffs(e[1], x))
        return out
    return None


def _poly_mul(a, b):
    if a is None or b is None:
        return None
    out = [("int", 0)] * (len(a) + len(b) - 1)
    for i, p in enumerate(a):
        for j, q in enumerate(b):
            out[i + j] = _add(out[i + j], _mul(p, q))
    return out


def identity_conds(h: str, l: tuple, r: tuple, ctx: Ctx) -> list:
    """Second batch: EqQ or NeQ between terms that depend on x (through a variable read as a
    polynomial) compares them as functions of x, as Mathematica's PossibleZeroQ of the difference
    does; for polynomials that is a comparison of coefficients, each read on values."""
    a, b = poly_coeffs(l, ctx.x), poly_coeffs(r, ctx.x)
    if a is None or b is None:
        raise Unsupported("condition", f"a condition on {ctx.x}, which is not a free parameter")
    n = max(len(a), len(b))
    a, b = a + [("int", 0)] * (n - len(a)), b + [("int", 0)] * (n - len(b))
    pairs = [(p, q) for p, q in zip(a, b) if p != q]
    ctx.features.add("identity")
    if not pairs:
        raise Unsupported("condition", "a comparison of identical polynomials")
    return [("eq" if h == "EqQ" else "ne", p, q) for p, q in pairs]


def total(e: tuple, x: str, naturals: set) -> bool:
    """Whether e is defined at every x (given that its parameters are): sums, products, natural
    powers (`naturals`: the exponents known to be natural numbers) and entire functions.  A
    function metavariable counts as total; a condition on it then also says that it is defined
    everywhere."""
    if e[0] == "bind" and e[1] in ("rubi1#PolynomialQuotient", "rubi1#PolynomialRemainder"):
        return True
    if e[0] == "bind" and e[1] == "calculus1#diff":
        return all(total(b, x, naturals) for b in e[3])
    if x not in expr_vars(e) or e[0] in ("var", "fn"):
        return True
    if e[0] == "app1":
        return e[1] in ("exp", "sin", "cos", "sinh", "cosh", "neg") and total(e[2], x, naturals)
    if e[0] == "app2":
        return e[1] in ("add", "sub", "mul") and total(e[2], x, naturals) and total(e[3], x, naturals)
    if e[0] == "pow":
        if x in expr_vars(e[2]):
            return x not in expr_vars(e[1]) and total(e[2], x, naturals)
        n = closed_value(e[2])
        return total(e[1], x, naturals) and (e[2] in [("var", v) for v in naturals]
                                             or n is not None and n.denominator == 1 and n >= 0)
    return False


def _inverse(e: tuple) -> tuple:
    return e[1] if e[0] == "pow" and e[2] == ("int", -1) else ("pow", e, ("int", -1))


def natural_test(conds: list):
    """The test whether the conditions make an exponent a natural number."""
    whole = [c[1] for c in conds if c[0] == "int"]
    known = [e for e in whole if any(
        c[0] in ("gt", "ge") and c[1] == e and closed_value(c[2]) is not None
        and closed_value(c[2]) >= (-1 if c[0] == "gt" else 0) for c in conds)]
    # m / 2 a natural number makes m one
    known += [e[2] for e in known if e[0] == "app2" and e[1] == "mul"
              and (n := closed_value(_inverse(e[3]))) is not None and n > 0 and n.denominator == 1]

    def natural(e) -> bool:
        n = closed_value(e)
        if n is not None:
            return n.denominator == 1 and n >= 0
        if e in known or (e[0] == "bind" and e[1] == "rubi1#Expon"):
            return True
        if e[0] == "app2" and e[1] in ("add", "mul"):
            return natural(e[2]) and natural(e[3])
        return False
    return natural


def polynomial(e, x: str, natural, polys: set) -> bool:
    """Whether e is written as a polynomial in x (`polys`: the functions with a PolyQ condition)."""
    if x not in expr_vars(e) or e == ("var", x):
        return True
    if e[0] == "fn":
        return e[1] in polys and len(e[2]) == 1 and polynomial(e[2][0], x, natural, polys)
    if e[0] == "app2":
        return e[1] in ("add", "sub", "mul") and all(polynomial(z, x, natural, polys) for z in e[2:4])
    if e[0] == "pow":
        return natural(e[2]) and polynomial(e[1], x, natural, polys)
    if e[0] == "bind":
        return e[1] in ("rubi1#PolynomialQuotient", "rubi1#PolynomialRemainder", "calculus1#diff") \
            and e[4] == [("var", x)] and all(polynomial(z, x, natural, polys) for z in e[3])
    return False


def check_polynomials(conds: list, terms: list, x: str) -> None:
    """RUBI's Coeff, Expon, PolynomialQuotient and PolynomialRemainder are read on polynomials; a
    rule that applies them to another function (a negative power of d + e x) would have a result
    that OSR never defines."""
    natural = natural_test(conds)
    polys = {c[3][0][1] for c in conds if c[0] == "pred" and c[1] == "rubi1#PolyQ" and c[3][0][0] == "fn"}
    for e in terms + [z for c in conds for z in cond_exprs(c)]:
        for t in subterms(e):
            if t[0] == "bind" and t[1].startswith("rubi1#") and t[1] != "rubi1#PolyQ" and not all(
                    polynomial(z, t[2], natural, polys) for z in t[3]):
                raise Unsupported(t[1].split("#")[1], t[1].split("#")[1] + " of a term the conditions "
                                  "do not make a polynomial")


def check_total(conds: list, x: str) -> None:
    """Refuse a comparison of functions of x (osr1#identity, osr1#constant: at every x) that would
    exclude the instances RUBI applies the rule to, because a side is undefined somewhere."""
    natural = natural_test(conds)
    naturals = {c[1][1] for c in conds if c[0] == "int" and c[1][0] == "var" and natural(c[1])}
    for c in conds:
        if c[0] == "or":
            for z in c[1:]:
                check_total([z], x)
        elif c[0] == "pred" and c[1] in ("osr1#identity", "osr1#constant"):
            # Constant by a sum only: v (a + b x) constant at every x would force v = 0.
            if not all(total(e, x, naturals) for e in c[3]) or (
                    c[1] == "osr1#constant" and any(
                        t[0] == "app2" and t[1] == "mul" and x in expr_vars(t[2])
                        and x in expr_vars(t[3]) for e in c[3] for t in subterms(e))):
                raise Unsupported("EqQ" if c[1] == "osr1#identity" else "FreeQ",
                                  "a condition on functions of x that are not defined at every x; "
                                  "OSR reads it at every x, which would exclude instances RUBI "
                                  "applies the rule to")


def literal(lit, ctx: Ctx) -> tuple:
    h, a = lit[0], lit[1:]
    c = lambda t: conv(t, ctx, False)  # noqa: E731
    zero = ("int", 0)
    if h in ("PolyQ", "NotPolyQ"):
        if ctx.numerical_checks and (h == "NotPolyQ" or not is_x(a[1], ctx)):
            base = c(a[1])
            if base == ("var", ctx.x):
                stride = ("int", 1)
            elif base[:2] == ("pow", ("var", ctx.x)) and ctx.x not in expr_vars(base[2]):
                stride = base[2]
            else:
                raise Unsupported("PolyQ", "not a power of the integration variable")
            return ("pred", "rubi1#PolyQ", ctx.x, [c(a[0])], [stride, ("int", int(h == "NotPolyQ"))])
        if not is_x(a[1], ctx):
            raise Unsupported("PolyQ", "PolyQ in a term other than the variable")
        return ("pred", "rubi1#PolyQ", ctx.x, [c(a[0])], [])
    if ctx.numerical_checks and h in ("RationalFunctionQ", "NotRationalFunctionQ"):
        if not is_x(a[1], ctx):
            raise Unsupported(h, "a basis other than the integration variable")
        return ("pred", "rubi1#RationalFunctionQ", ctx.x, [c(a[0])],
                [("int", int(h == "NotRationalFunctionQ"))])
    if h == "NotRationalQ":
        return ("nrat", c(a[0]))
    if h in rubi_readings.PREDICATES:
        fs = a[:-1] if h == "PiecewiseLinearQ" else a
        if h == "PiecewiseLinearQ" and len(fs) > 1:  # the head is for one function
            raise Unsupported("PiecewiseLinearQ", "the readings write one condition per function")
        return ("pred", rubi_readings.PREDICATES[h], ctx.x, [c(f) for f in fs], [])
    if h == "ConstQ":
        name = "audit#RationalConstant" if ctx.numerical_checks else "osr1#constant"
        return ("pred", name, ctx.x, [c(a[0])], [])
    if ctx.v2 and h in ("EqQ", "NeQ"):
        l, r = c(a[0]), c(a[1])
        if ctx.x in expr_vars(l) + expr_vars(r):
            if h == "EqQ" and ctx.numerical_checks:
                return ("pred", "audit#RationalIdentity", ctx.x, [l, r], [])
            if h == "EqQ" and ctx.agree and not (total(l, ctx.x, set()) and total(r, ctx.x, set())):
                return ("pred", "osr1#agree", ctx.x, [l, r], [])
            if h == "EqQ":
                return ("pred", "osr1#identity", ctx.x, [l, r], [])
            if ctx.linear:
                try:
                    acc = None
                    for cond in identity_conds(h, l, r, ctx):
                        acc = cond if acc is None else ("or", acc, cond)
                    return acc
                except Unsupported:
                    pass
            if ctx.numerical_checks:
                return ("pred", "rubi1#DifferentFunctions", ctx.x, [l, r], [])
            raise Unsupported("NeQ", "NeQ between functions of x (its negation of an identity is "
                              "not a condition core v2 has)")
    if h == "NeQ" and ctx.linear:
        l, r = c(a[0]), c(a[1])
        if ctx.x in expr_vars(l) + expr_vars(r):
            acc = None
            for cond in identity_conds(h, l, r, ctx):
                acc = cond if acc is None else ("or", acc, cond)
            return acc
    if h == "NeQ": return ("ne", c(a[0]), c(a[1]))
    if h == "EqQ": return ("eq", c(a[0]), c(a[1]))
    if ctx.numerical_checks and h in ("GtQ", "LtQ", "GeQ", "LeQ", "PosQ", "NegQ", "NotPosQ", "NotNegQ"):
        def scalar(t):
            e = c(t)
            if ctx.x in expr_vars(e):
                return ("bind", "audit#ConstantValue", ctx.x, [e], [])
            return e
        k = "ge" if h in ("GeQ", "LeQ", "NotPosQ", "NotNegQ") else "gt"
        l, r = scalar(a[0]), scalar(a[1]) if len(a) == 2 else zero
        return (k, r, l) if h in ("LtQ", "LeQ", "NegQ", "NotPosQ") else (k, l, r)
    if h == "GtQ": return ("gt", c(a[0]), c(a[1]))
    if h == "LtQ": return ("gt", c(a[1]), c(a[0]))
    if h == "GeQ": return ("ge", c(a[0]), c(a[1]))
    if h == "LeQ": return ("ge", c(a[1]), c(a[0]))
    if h == "IntegerQ": return ("int", c(a[0]))
    if h == "NotIntegerQ": return ("nint", c(a[0]))
    if h == "RationalQ": return ("rat", c(a[0]))
    if h == "Defined": return ("defined", c(a[0]))
    if h == "OffCut": return ("offCutComplex", c(a[0]))
    if h == "PosQ": return ("gt", c(a[0]), zero)
    if h == "NegQ": return ("gt", zero, c(a[0]))
    if h == "NotPosQ": return ("ge", zero, c(a[0]))
    if h == "NotNegQ": return ("ge", c(a[0]), zero)
    raise Unsupported(h)


def clause_conds(cl, ctx) -> list:
    if len(cl) == 1 and cl[0][0] == "EqQ" and ctx.linear:
        l, r = conv(cl[0][1], ctx, False), conv(cl[0][2], ctx, False)
        if ctx.x in expr_vars(l) + expr_vars(r):
            try:
                return identity_conds("EqQ", l, r, ctx)
            except Unsupported:
                if not ctx.v2:
                    raise
    acc = literal(cl[0], ctx)
    for lit in cl[1:]:
        acc = ("or", acc, literal(lit, ctx))
    return [acc]
