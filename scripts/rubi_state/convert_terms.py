"""Lower parsed Rubi terms to OSR v1 and v2 expressions."""

from __future__ import annotations

import rubi_shapes
from fractions import Fraction

from .bindings import X_BINDERS, atoms
from .config import Unsupported
from .expressions import expr_vars, fn_at
from .range_data import MARKER
from .symbols import (EXPANSIONS, IDENTITY_HELPERS, OP1, POINT_ARITY, POINT_HEADS,
                      RECIPROCAL_INVERSE, SPECIAL_FUNCTIONS)
from .terms import Ctx, _add, _mul, chain, is_x, subst_expr, vname


def derivative(e: tuple, x: str) -> tuple:
    """Mathematica's D[e, x] of a polynomial expression in x (sums, products, integer powers).

    Only for polynomials, whose derivative is again a polynomial defined wherever e is; other
    terms are unsupported. Terms free of x have derivative 0."""
    if x not in expr_vars(e):
        return ("int", 0)
    k = e[0]
    if k == "var":
        return ("int", 1)
    if k == "app2" and e[1] == "add":
        return _add(derivative(e[2], x), derivative(e[3], x))
    if k == "app2" and e[1] == "mul":
        return _add(_mul(derivative(e[2], x), e[3]), _mul(e[2], derivative(e[3], x)))
    if k == "pow" and e[2][0] == "int" and e[2][1] >= 1:
        n = e[2][1]
        low = e[1] if n == 2 else ("pow", e[1], ("int", n - 1))
        return _mul(_mul(("int", n), low), derivative(e[1], x))
    raise Unsupported("D", "D of a term that is not a polynomial in x")


def conv(t, ctx: Ctx, in_result: bool, point=None) -> tuple:
    """A FullForm term as an expression tuple; holes only in results."""
    if isinstance(t, bool):
        raise Unsupported(str(t))
    if isinstance(t, int):
        return ("int", t)
    if isinstance(t, float):
        raise Unsupported("a floating-point number")
    if isinstance(t, str):
        if t == "Pi":
            return ("pi",)
        if t == "E":
            return ("app1", "exp", ("int", 1))
        if ctx.v2 and t.startswith(MARKER):
            return ("var", ctx.markers[t])
        if ctx.v2 and t in ("ImaginaryI", "I"):
            return ("head", "nums1#i", [])
        if ctx.v2 and t == "EulerGamma":
            return ("head", "nums1#gamma", [])
        if t in ("ImaginaryI", "I"):
            raise Unsupported("ImaginaryI", "the imaginary unit, which v1 does not interpret")
        if t in SPECIAL_FUNCTIONS or t.startswith("$"):
            raise Unsupported(t)
        if vname(t) in ctx.linear:
            cs = ctx.linear[vname(t)]
            acc = ("app2", "add", ("var", cs[0]), ("app2", "mul", ("var", cs[1]), ("var", ctx.x)))
            if len(cs) > 2:
                acc = ("app2", "add", acc,
                       ("app2", "mul", ("var", cs[2]), ("pow", ("var", ctx.x), ("int", 2))))
            return acc
        if ctx.v2 and vname(t) in ctx.funcs:
            return ("fn", vname(t), [("var", ctx.x)])
        return ("var", vname(t))
    head, args = t[0], t[1:]
    if not isinstance(head, str):
        raise Unsupported("a compound head")
    if ctx.v2:
        e = conv_v2(head, args, t, ctx, in_result, point)
        if e is not None:
            return e
    if (head == "Coefficient" and len(args) == 3 and isinstance(args[0], str)
            and vname(args[0]) in ctx.linear and is_x(args[1], ctx) and isinstance(args[2], int)
            and args[2] >= 0):
        cs = ctx.linear[vname(args[0])]
        return ("var", cs[args[2]]) if args[2] < len(cs) else ("int", 0)
    if head == "D" and len(args) == 2 and is_x(args[1], ctx) and ctx.v2:
        # the polynomial derivative of v1 first, for a term with no core v2 construct (it would
        # read a function metavariable as a constant)
        v2_atoms = ctx.funcs | set(POINT_HEADS) | X_BINDERS | EXPANSIONS | {
            "Complex", "ImaginaryI", "I", "IntHide", "Coefficient", "Coeff"}
        names = {a for a in atoms(args[0], set())} | set(heads_of(args[0]))
        try:
            if names & v2_atoms or any(a.startswith(MARKER) for a in names):
                raise Unsupported("D")
            return conv(["D"] + list(args), _v1_view(ctx), in_result, point)
        except Unsupported:
            ctx.features.add("D")
            return ("bind", "calculus1#diff", ctx.x, [conv(args[0], ctx, in_result, point)],
                    [("var", ctx.x)])
    if head == "D" and len(args) == 2 and is_x(args[1], ctx):
        # Only of terms in x, the FreeQ metavariables and the variables read as polynomials: a
        # wildcard without FreeQ is stated only where it is free of x, where D would be 0.
        if not atoms(args[0], set()) <= ctx.freeq | set(ctx.linear) | {ctx.x, "Pi", "E"}:
            raise Unsupported("D", "D of a wildcard that may depend on x")
        ctx.features.add("D")
        return derivative(conv(args[0], ctx, in_result, point), ctx.x)
    if head in ("Add", "Multiply", "Star"):
        if not args:
            raise Unsupported(f"empty {head}")
        xs = [conv(a, ctx, in_result, point) for a in args]
        return chain("add" if head == "Add" else "mul", xs)
    if head == "Power" and len(args) == 2:
        if args[0] == "E":
            return ("app1", "exp", conv(args[1], ctx, in_result, point))
        return ("pow", conv(args[0], ctx, in_result, point), conv(args[1], ctx, in_result, point))
    if head == "Sqrt" and len(args) == 1:
        return ("app2", "root", conv(args[0], ctx, in_result, point), ("int", 2))
    if head == "Rt" and len(args) == 2:
        if not isinstance(args[1], int) or args[1] < 2:
            raise Unsupported("Rt", "Rt with a symbolic or non-positive index")
        ctx.roots.add("Rt")
        u = conv(args[0], ctx, in_result, point)
        if args[1] == 2:
            return ("app2", "root", u, ("int", 2))
        return ("pow", u, ("pow", ("int", args[1]), ("int", -1)))
    if head in OP1 and len(args) == 1:
        return ("app1", OP1[head], conv(args[0], ctx, in_result, point))
    if head in RECIPROCAL_INVERSE and len(args) == 1:
        return ("app1", RECIPROCAL_INVERSE[head], ("pow", conv(args[0], ctx, in_result, point), ("int", -1)))
    if head in IDENTITY_HELPERS:
        if head in ("ExpandIntegrand",) and len(args) == 3:
            ctx.helpers.add(head)
            return ("app2", "mul", conv(args[0], ctx, in_result, point), conv(args[1], ctx, in_result, point))
        if len(args) == 1 or (len(args) == 2 and isinstance(args[1], str) and vname(args[1]) == ctx.x):
            ctx.helpers.add(head)
            return conv(args[0], ctx, in_result, point)
        raise Unsupported(head, f"{head} with {len(args)} arguments")
    if head == "Dist" and len(args) in (2, 3):
        ctx.helpers.add(head)
        return ("app2", "mul", conv(args[0], ctx, in_result, point), conv(args[1], ctx, in_result, point))
    if head in ("Int", "Unintegrable", "CannotIntegrate") + (("IntHide",) if ctx.v2 else ()) and len(args) == 2:
        if not in_result:
            raise Unsupported("Int", "an integral outside the result")
        if not (isinstance(args[1], str) and vname(args[1]) == ctx.x):
            raise Unsupported("Int", "an integral in another variable")
        if head not in ("Int", "IntHide"):
            ctx.helpers.add(head)
        inner = ctx.sub()
        h = conv(args[0], inner, False)
        ctx.helpers |= inner.helpers
        ctx.roots |= inner.roots
        return ctx.hole(h, point)
    if head == "Subst" and len(args) == 3:
        if not (isinstance(args[1], str) and vname(args[1]) == ctx.x):
            raise Unsupported("Subst", "a substitution for another variable")
        if not in_result:
            raise Unsupported("Subst", "a substitution outside the result")
        g = conv(args[2], ctx, False)
        if point is not None:
            g = subst_expr(g, ctx.x, point)
        if isinstance(args[0], list) and args[0] and args[0][0] in ("Int", "Unintegrable"):
            return conv(args[0], ctx, True, g)
        # Subst[u, x, g] = u with x replaced by g.
        inner = conv(args[0], ctx, True, g)
        return subst_expr(inner, ctx.x, g)
    if head == "With" and len(args) == 2:
        raise Unsupported("With", "With below the top of the result")
    if head in SPECIAL_FUNCTIONS:
        raise Unsupported(head)
    raise Unsupported(head)


def heads_of(t) -> list:
    if isinstance(t, list) and t:
        return ([t[0]] if isinstance(t[0], str) else []) + [h for z in t[1:] for h in heads_of(z)]
    return []


def _v1_view(ctx: Ctx) -> Ctx:
    """The context read as v1 would, for one D: the polynomial derivative is tried first, and
    only a term it cannot differentiate becomes the binder head."""
    v = ctx.sub()
    v.holes, v.substs = ctx.holes, ctx.substs
    v.helpers, v.roots = ctx.helpers, ctx.roots
    v.v2 = False
    return v


def is_successor(c, b) -> bool:
    """Whether c = b + 1, for terms that are polynomials in their other subterms."""
    def poly(t) -> dict:
        if isinstance(t, list) and t[0] == "Add":
            out: dict = {}
            for u in t[1:]:
                for k, v in poly(u).items():
                    out[k] = out.get(k, 0) + v
            return {k: v for k, v in out.items() if v}
        if isinstance(t, list) and t[0] == "Multiply":
            out = {(): Fraction(1)}
            for u in t[1:]:
                p, new = poly(u), {}
                for k, v in out.items():
                    for l, w in p.items():
                        m = tuple(sorted(k + l))
                        new[m] = new.get(m, 0) + v * w
                out = {k: v for k, v in new.items() if v}
            return out
        try:
            n = Fraction(str(t))
        except ValueError:
            if isinstance(t, list) and t[0] == "Power" and t[2] in (-1, "-1"):
                try:
                    return {(): 1 / Fraction(str(t[1]))}
                except ValueError:
                    pass
            return {(repr(t),): Fraction(1)}
        return {(): n} if n else {}
    return poly(c) == poly(["Add", b, "1"])


def is_three_f_two(upper, lower) -> bool:
    """Whether the parameters are (1, s, s; s + 1/2, s + 1)."""
    return (len(upper) == 3 and len(lower) == 2 and str(upper[0]) == "1" and upper[1] == upper[2]
            and is_successor(["Add", lower[0], ["Multiply", 1, ["Power", 2, -1]]], upper[1])
            and is_successor(lower[1], upper[1]))


def conv_v2(head: str, args: list, t, ctx: Ctx, in_result: bool, point):
    """Core v2 readings of a compound term, or None for the v1 reading."""
    c = lambda u: conv(u, ctx, in_result, point)  # noqa: E731
    if vname(head) in ctx.funcs:
        return ("fn", vname(head), [c(a) for a in args])
    if ctx.numerical_checks and (head, len(args)) in {("Mod", 2), ("Floor", 1)}:
        ts = [c(a) for a in args]
        if all(ctx.x not in expr_vars(a) for a in ts):
            return ("head", "audit#" + head, ts)
    if head == "Complex" and len(args) == 2:
        return chain("add", [c(args[0]), ("app2", "mul", c(args[1]), ("head", "nums1#i", []))])
    if head in ("IntPart", "FracPart") and len(args) == 1:
        # IntPart[u] is an integer k and FracPart[u] = u - k, where k depends on how u is
        # written; stated for every integer k (docs/core-v2.md, section 1)
        arg = c(args[0])
        if fn_at(arg, ctx.x):
            raise Unsupported(head, f"{head} of a wildcard that may depend on x (RUBI's rule has no "
                              "FreeQ test for it)")
        k = ctx.integer_part(arg)
        return k if head == "IntPart" else _add(arg, _mul(("int", -1), k))
    if head == "Gamma" and len(args) == 2:  # the upper incomplete gamma function
        return ("head", "rubi1#Gamma", [c(a) for a in args])
    if head in POINT_HEADS and len(args) == POINT_ARITY.get(head, 1):
        return ("head", POINT_HEADS[head], [c(a) for a in args])
    if head == "HypergeometricPFQ" and len(args) == 3:
        # The two lists one after the other, behind the number of upper parameters
        # (OSR/Heads/HypergeometricPFQ.lean, which defines it for p <= q and for one kind of 3F2).
        if not all(isinstance(a, list) and a and a[0] == "List" for a in args[:2]):
            raise Unsupported(head, f"{head} with parameters that are not written as lists")
        upper, lower = args[0][1:], args[1][1:]
        if len(upper) > len(lower) and not is_three_f_two(upper, lower):
            raise Unsupported(head, f"{head} with more upper than lower parameters")
        return ("head", "rubi1#" + head, [("int", len(upper))] + [c(a) for a in upper + lower + [args[2]]])
    if head == "Hypergeometric2F1" and len(args) == 4:
        # OSR/Heads/Hypergeometric2F1.lean defines it for c = b + 1 and c = a + 1
        if not (is_successor(args[2], args[1]) or is_successor(args[2], args[0])):
            raise Unsupported(head, f"{head}[a, b, c, z] with c neither a + 1 nor b + 1")
        return ("head", "rubi1#" + head, [c(a) for a in args])
    if head == "AppellF1" and len(args) == 6:
        # OSR/Heads/AppellF1.lean defines it for c = a + 1
        if not is_successor(args[3], args[0]):
            raise Unsupported(head, f"{head}[a, b1, b2, c, x, y] with c other than a + 1")
        return ("head", "rubi1#" + head, [c(a) for a in args])
    if head in ("PolynomialQuotient", "PolynomialRemainder") and len(args) == 3 and is_x(args[2], ctx):
        return ("bind", "rubi1#" + head, ctx.x, [c(args[0]), c(args[1])], [("var", ctx.x)])
    if head in ("Coeff", "Coefficient") and len(args) == 3 and is_x(args[1], ctx) and not (
            isinstance(args[0], str) and vname(args[0]) in ctx.linear):
        return ("bind", "rubi1#Coeff", ctx.x, [c(args[0])], [c(args[2])])
    if head in ("Expon", "Exponent") and len(args) == 2 and is_x(args[1], ctx):
        return ("bind", "rubi1#Expon", ctx.x, [c(args[0])], [])
    if (ctx.numerical_checks and head in ("Expon", "Exponent") and len(args) == 3 and
            is_x(args[1], ctx) and args[2] == "Min"):
        return ("bind", "audit#ExponMin", ctx.x, [c(args[0])], [])
    if head in EXPANSIONS:
        ctx.expansions.add(head)
        vals = [a for a in args if not is_x(a, ctx)]
        if head == "ExpandLinearProduct" and len(args) == 5:
            vals = args[:2]
        elif head in ("ExpandTrig", "ExpandTrigReduce", "ExpandTrigToExp") and len(args) in (2, 3):
            vals = args[:-1]
        elif len(vals) != 1:
            raise Unsupported(head, f"{head} with {len(args)} arguments")
        return chain("mul", [c(a) for a in vals])
    return rubi_shapes.convert(head, args, c) if ctx.shapes or head == "Sum" else None
