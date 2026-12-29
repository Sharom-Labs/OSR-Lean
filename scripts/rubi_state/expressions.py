"""Inspect expressions and the names, symbols and exponents they contain."""

from __future__ import annotations

# ------------------------------------------------------------------ rules

def children(e) -> list:
    """The subexpressions of a core v2 node (head, fn: arguments; bind: bodies, then arguments)."""
    if e[0] in ("head", "fn"):
        return list(e[2])
    if e[0] == "bind":
        return list(e[3]) + list(e[4])
    return []


def expr_vars(e, out=None) -> list:
    out = [] if out is None else out
    if e[0] in ("head", "fn"):
        for a in e[2]:
            expr_vars(a, out)
    elif e[0] == "bind":
        for b in e[3]:
            for v in expr_vars(b):
                if v != e[2] and v not in out:
                    out.append(v)
        for a in e[4]:
            expr_vars(a, out)
    elif e[0] == "var":
        if e[1] not in out:
            out.append(e[1])
    elif e[0] == "app1":
        expr_vars(e[2], out)
    elif e[0] == "app2":
        expr_vars(e[2], out)
        expr_vars(e[3], out)
    elif e[0] == "pow":
        expr_vars(e[1], out)
        expr_vars(e[2], out)
    return out


def cond_exprs(c) -> list:
    """The expressions of a condition (a predicate head as its binder form)."""
    if c[0] == "or":
        return cond_exprs(c[1]) + cond_exprs(c[2])
    if c[0] == "pred":
        return [("bind",) + tuple(c[1:])]
    return list(c[1:])


def expr_heads(e, out: set) -> set:
    if e[0] in ("head", "bind"):
        out.add(e[1])
    for z in children(e):
        expr_heads(z, out)
    if e[0] == "app1":
        expr_heads(e[2], out)
    elif e[0] in ("app2",):
        expr_heads(e[2], out)
        expr_heads(e[3], out)
    elif e[0] == "pow":
        expr_heads(e[1], out)
        expr_heads(e[2], out)
    return out


def cond_vars(c, out=None) -> list:
    out = [] if out is None else out
    if c[0] == "pred":
        expr_vars(("bind",) + tuple(c[1:]), out)
    elif c[0] == "or":
        cond_vars(c[1], out)
        cond_vars(c[2], out)
    else:
        for e in c[1:]:
            expr_vars(e, out)
    return out


def expr_ops(e, out: set) -> set:
    for z in children(e):
        expr_ops(z, out)
    if e[0] == "app1":
        out.add(e[1])
        expr_ops(e[2], out)
    elif e[0] == "app2":
        out.add(e[1])
        expr_ops(e[2], out)
        expr_ops(e[3], out)
    elif e[0] == "pow":
        out.add("pow")
        expr_ops(e[1], out)
        expr_ops(e[2], out)
    return out


def closed_value(e):
    """Exact rational value of a closed arithmetic expression, or None."""
    from fractions import Fraction
    if e[0] == "int":
        return Fraction(e[1])
    if e[0] == "app2" and e[1] in ("add", "mul"):
        a, b = closed_value(e[2]), closed_value(e[3])
        if a is None or b is None:
            return None
        return a + b if e[1] == "add" else a * b
    if e[0] == "pow":
        a, b = closed_value(e[1]), closed_value(e[2])
        if a is None or b is None or b.denominator != 1 or (a == 0 and b < 0):
            return None
        return a ** int(b)
    return None


def fractional_exponents(e, out: list) -> list:
    """Closed non-integer exponents of powers in e."""
    for z in children(e):
        fractional_exponents(z, out)
    if e[0] == "pow":
        v = closed_value(e[2])
        if v is not None and v.denominator != 1:
            out.append(str(v))
        fractional_exponents(e[1], out)
        fractional_exponents(e[2], out)
    elif e[0] == "app1":
        fractional_exponents(e[2], out)
    elif e[0] == "app2":
        fractional_exponents(e[2], out)
        fractional_exponents(e[3], out)
    return out


def exponent_vars(e, out: set) -> set:
    for z in children(e):
        exponent_vars(z, out)
    if e[0] == "pow":
        out |= set(expr_vars(e[2]))
        exponent_vars(e[1], out)
    elif e[0] == "app1":
        exponent_vars(e[2], out)
    elif e[0] == "app2":
        exponent_vars(e[2], out)
        exponent_vars(e[3], out)
    return out


def subterms(e):
    """e and the terms inside it."""
    yield e
    for z in children(e) + ([e[2]] if e[0] == "app1" else [e[2], e[3]] if e[0] == "app2"
                            else [e[1], e[2]] if e[0] == "pow" else []):
        yield from subterms(z)


def fn_at(e, x: str, known=()) -> bool:
    """Whether e applies a function metavariable (other than the `known` ones) to a term with x
    free in it."""
    if e[0] == "fn" and x in expr_vars(e) and e[1] not in known:
        return True
    if e[0] == "bind":
        return any(fn_at(z, x, known) for z in e[4]) or (
            e[2] != x and any(fn_at(z, x, known) for z in e[3]))
    return any(fn_at(z, x, known) for z in children(e) + (
        [e[2]] if e[0] == "app1" else [e[2], e[3]] if e[0] == "app2"
        else [e[1], e[2]] if e[0] == "pow" else []))


def _uses_fn(e, f: str) -> bool:
    if e[0] == "fn" and e[1] == f:
        return True
    subs = children(e) + ([e[2]] if e[0] == "app1" else [e[2], e[3]] if e[0] == "app2"
                          else [e[1], e[2]] if e[0] == "pow" else [])
    return any(_uses_fn(z, f) for z in subs)
