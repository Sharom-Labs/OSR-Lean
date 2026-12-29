"""Determine whether a v1 statement covers all exponents."""

from __future__ import annotations

from fractions import Fraction

# ------------------------------------------------------ exponent coverage
#
# A v1 proof reads `arith1#power` only at integer exponents. A record covers
# every exponent only if each exponent in its pattern and replacement is an
# integer for every instance its conditions allow, and no `arith1#root` has a
# symbolic index.

def _op(x: dict):
    a = x.get("applicant", {})
    return f"{a.get('cd')}#{a.get('name')}" if a.get("kind") == "OMS" else None


def lin(e):
    """`e` as a linear form (coefficients by variable, constant), or None."""
    k = e.get("kind")
    if k == "OMI":
        return {}, Fraction(int(e["integer"]))
    if k == "OMV":
        return {e["name"]: Fraction(1)}, Fraction(0)
    if k != "OMA":
        return None
    op = _op(e)
    parts = [lin(a) for a in e["arguments"]]
    if any(p is None for p in parts):
        return None
    if op in ("arith1#plus", "arith1#minus", "arith1#unary_minus"):
        signs = [1] * len(parts)
        if op == "arith1#minus":
            signs = [1, -1]
        elif op == "arith1#unary_minus":
            signs = [-1]
        co, c0 = {}, Fraction(0)
        for sign, (c, k0) in zip(signs, parts):
            for v, q in c.items():
                co[v] = co.get(v, 0) + sign * q
            c0 += sign * k0
        return {v: q for v, q in co.items() if q}, c0
    if op == "arith1#times":
        scalar, linear = Fraction(1), None
        for c, k0 in parts:
            if c:
                if linear is not None:
                    return None
                linear = (c, k0)
            else:
                scalar *= k0
        if linear is None:
            return {}, scalar
        return {v: q * scalar for v, q in linear[0].items() if q * scalar}, linear[1] * scalar
    if op == "arith1#power":
        (cb, kb), (ce, ke) = parts
        if cb or ce or ke.denominator != 1 or (kb == 0 and ke < 0):
            return None
        return {}, kb ** int(ke)
    return None


def _sub(a, b):
    co = dict(a[0])
    for v, q in b[0].items():
        co[v] = co.get(v, 0) - q
    return {v: q for v, q in co.items() if q}, a[1] - b[1]


def _solve(form, known: set, member: bool) -> set:
    """Variables forced to be integers by `form ∈ ℤ` (member) or `form = 0`:
    one unknown variable `v` with coefficient `c`, where `form - c v` over `c`
    has integer coefficients on known integers and an integer constant (and,
    for membership, `1 / c` is an integer)."""
    if form is None:
        return set()
    co, c0 = form
    unknown = [v for v in co if v not in known]
    if len(unknown) != 1:
        return set()
    c = co[unknown[0]]
    if member and (1 / c).denominator != 1:
        return set()
    if (c0 / c).denominator != 1 or any((q / c).denominator != 1 for v, q in co.items() if v in known):
        return set()
    return set(unknown)


def _forces(c: dict, known: set) -> set:
    op = _op(c) if c.get("kind") == "OMA" else None
    args = c.get("arguments", [])
    if op == "set1#in" and args[1].get("kind") == "OMS" and args[1].get("name") == "Z":
        return _solve(lin(args[0]), known, True)
    if op == "relation1#eq":
        a, b = lin(args[0]), lin(args[1])
        return _solve(_sub(a, b) if a is not None and b is not None else None, known, False)
    if op == "logic1#and":
        out = set()
        for _ in range(len(args) + 1):
            new = set().union(*(_forces(d, known | out) for d in args)) - known
            if new <= out:
                break
            out |= new
        return out
    if op == "logic1#or":
        sets = [_forces(d, known) for d in args]
        return set.intersection(*sets) if sets else set()
    return set()


def integer_facts(conditions: list):
    """Variables the conditions force to be integers, and the linear forms
    they assert to be integers."""
    known: set = set()
    while True:
        new = set().union(*(_forces(c, known) for c in conditions)) - known if conditions else set()
        if not new:
            break
        known |= new
    asserted = []
    for c in conditions:
        if c.get("kind") == "OMA" and _op(c) == "set1#in" and c["arguments"][1].get("name") == "Z":
            form = lin(c["arguments"][0])
            if form is not None:
                asserted.append(form)
    return known, asserted


def is_integer(e: dict, known: set, asserted: list) -> bool:
    form = lin(e)
    if form is not None:
        for base in [({}, Fraction(0))] + asserted:
            co, c0 = _sub(form, base)
            if c0.denominator == 1 and all(v in known and q.denominator == 1 for v, q in co.items()):
                return True
    k = e.get("kind")
    if k == "OMV":
        return e["name"] in known
    if k != "OMA":
        return k == "OMI"
    op, args = _op(e), e["arguments"]
    if op in ("arith1#plus", "arith1#times", "arith1#minus", "arith1#unary_minus"):
        return all(is_integer(a, known, asserted) for a in args)
    if op == "arith1#power":
        return (is_integer(args[0], known, asserted) and args[1].get("kind") == "OMI"
                and int(args[1]["integer"]) >= 0)
    return False


def exponent_class(rule: dict) -> str:
    """"literal": every exponent is a constant integer; "forced": symbolic
    exponents that the conditions force to be integers; "free": some exponent
    or root index may be a non-integer."""
    known, asserted = integer_facts(rule.get("conditions") or [])
    found = {"symbolic": False, "free": False}

    def walk(x):
        if isinstance(x, list):
            for y in x:
                if isinstance(y, (list, dict)):
                    walk(y)
            return
        if not isinstance(x, dict):
            return
        if x.get("kind") == "OMA":
            op, args = _op(x), x["arguments"]
            if op == "arith1#power" or op == "arith1#root":
                ex = args[1]
                form = lin(ex)
                if form is None or form[0] or form[1].denominator != 1:
                    found["symbolic"] = True
                    if op == "arith1#root" or not is_integer(ex, known, asserted):
                        found["free"] = True
        for v in x.values():
            if isinstance(v, (list, dict)):
                walk(v)

    walk(rule.get("pattern"))
    walk(rule.get("replacement"))
    return "free" if found["free"] else ("forced" if found["symbolic"] else "literal")
