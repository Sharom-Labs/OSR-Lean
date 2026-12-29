"""Parsed term context, names and substitution in expressions."""

from __future__ import annotations

import re

from .config import Unsupported
from .expressions import expr_vars

NUMERIC_PREDICATES = {"IntegerQ", "IntegersQ", "IGtQ", "ILtQ", "IGeQ", "ILeQ", "GtQ", "LtQ", "GeQ",
                      "LeQ", "RationalQ", "FractionQ", "HalfIntegerQ", "Greater", "Less",
                      "GreaterEqual", "LessEqual"}


def vname(atom: str) -> str:
    return atom.split("_")[0].rstrip(".")


def is_pattern_atom(atom) -> bool:
    return isinstance(atom, str) and bool(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*[_.]+[A-Za-z]*", atom))


def subst_term(t, env: dict):
    """Replace the plain symbols of `t` named in env (With constants, Subst)."""
    if isinstance(t, list):
        return [t[0]] + [subst_term(a, env) for a in t[1:]]
    if isinstance(t, str) and vname(t) in env and not is_pattern_atom(t):
        return env[vname(t)]
    return t


class Ctx:
    """State of one translation: holes, helper and root notes."""

    def __init__(self, x: str):
        self.x = x
        self.holes: list[tuple[str, tuple]] = []  # (name, integrand)
        self.substs: list[tuple[str, tuple]] = []  # (name, point)
        self.helpers: set[str] = set()
        self.roots: set[str] = set()
        self.with_used = False
        # Second batch: variables v with LinearQ[v, x] or QuadraticQ[v, x], read as the
        # polynomial v0 + v1 x (+ v2 x^2): v -> [v0, v1(, v2)].
        self.linear: dict[str, list[str]] = {}
        self.features: set[str] = set()
        self.freeq: set[str] = set()
        # core v2
        self.v2 = False
        self.shapes = False  # rewritten by scripts/rubi_shapes.py
        self.numerical_checks = False
        self.agree = False  # rewritten by scripts/rubi_readings.py: see `literal`
        self.funcs: set[str] = set()  # wildcards read as function metavariables
        self.expansions: set[str] = set()
        self.markers: dict[str, str] = {}  # local bound to a residual integral -> its hole
        self.used: set[str] = set()  # every name of the rule, for fresh ones
        self.integer_parts: dict[str, tuple] = {}  # argument of IntPart/FracPart -> its integer k

    def sub(self) -> "Ctx":
        """A context for a residual integrand: its own holes, the same reading of variables."""
        inner = Ctx(self.x)
        inner.linear = self.linear
        inner.features = self.features
        inner.freeq = self.freeq
        inner.v2 = self.v2
        inner.shapes = self.shapes
        inner.agree = self.agree
        inner.numerical_checks = self.numerical_checks
        inner.funcs = self.funcs
        inner.expansions = self.expansions
        inner.markers = self.markers
        inner.used = self.used
        inner.integer_parts = self.integer_parts
        return inner

    def integer_part(self, arg: tuple) -> tuple:
        """The integer standing for IntPart of `arg`: a function metavariable `k` applied to it."""
        key = repr(arg)
        if key not in self.integer_parts:
            name = next(n for n in ["k"] + [f"k{i}" for i in range(1, 99)] if n not in self.used)
            self.used.add(name)
            self.integer_parts[key] = (name, arg)
        return ("fn", self.integer_parts[key][0], [arg])

    def hole(self, integrand: tuple, point=None) -> tuple:
        name = f"I{len(self.holes) + 1}"
        self.holes.append((name, integrand))
        if point is not None:
            self.substs.append((name, point))
        return ("var", name)


def chain(op: str, args: list) -> tuple:
    acc = args[0]
    for a in args[1:]:
        acc = ("app2", op, acc, a)
    return acc


def subst_expr(e: tuple, var: str, g: tuple) -> tuple:
    if e[0] == "var":
        return g if e[1] == var else e
    if e[0] in ("int", "pi"):
        return e
    if e[0] == "app1":
        return ("app1", e[1], subst_expr(e[2], var, g))
    if e[0] == "app2":
        return ("app2", e[1], subst_expr(e[2], var, g), subst_expr(e[3], var, g))
    if e[0] == "pow":
        return ("pow", subst_expr(e[1], var, g), subst_expr(e[2], var, g))
    if e[0] in ("head", "fn"):
        return (e[0], e[1], [subst_expr(a, var, g) for a in e[2]])
    if e[0] == "bind":
        _, sym, y, bodies, args = e
        if y != var:
            if y in expr_vars(g):
                raise Unsupported("Subst", "a substitution into a binder head that would capture")
            bodies = [subst_expr(b, var, g) for b in bodies]
        return ("bind", sym, y, bodies, [subst_expr(a, var, g) for a in args])
    raise AssertionError(e)


def is_x(t, ctx: Ctx) -> bool:
    return isinstance(t, str) and vname(t) == ctx.x


def _add(a: tuple, b: tuple) -> tuple:
    if a == ("int", 0):
        return b
    if b == ("int", 0):
        return a
    return ("app2", "add", a, b)


def _mul(a: tuple, b: tuple) -> tuple:
    if a == ("int", 0) or b == ("int", 0):
        return ("int", 0)
    if a == ("int", 1):
        return b
    if b == ("int", 1):
        return a
    return ("app2", "mul", a, b)
