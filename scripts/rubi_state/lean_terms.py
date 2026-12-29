"""Render expressions and conditions in Lean and OpenMath."""

from __future__ import annotations

import re


def omsym(s: str) -> str:
    cd, name = s.split("#")
    return f"⟨{lean_str(cd)}, {lean_str(name)}⟩"


def ff(t) -> str:
    """FullForm text of a parsed term (as in data/*.tsv)."""
    if isinstance(t, list):
        head, *args = t
        inner = ", ".join(ff(a) for a in args)
        return "{" + inner + "}" if head == "List" else f"{ff(head)}[{inner}]"
    return str(t)


# ------------------------------------------------------------------- Lean

def lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_expr(e) -> str:
    k = e[0]
    if k == "var":
        return f"(.var {lean_str(e[1])})"
    if k == "int":
        return f"(.int {e[1]})" if e[1] >= 0 else f"(.int ({e[1]}))"
    if k == "pi":
        return "(.const .pi)"
    if k == "app1":
        return f"(.app1 .{e[1]} {lean_expr(e[2])})"
    if k == "app2":
        return f"(.app2 .{e[1]} {lean_expr(e[2])} {lean_expr(e[3])})"
    if k == "pow":
        return f"(.pow {lean_expr(e[1])} {lean_expr(e[2])})"
    if k == "head":
        return f"(.head {omsym(e[1])} {lean_args(e[2])})"
    if k == "fn":
        return f"(.fn {lean_str(e[1])} {lean_args(e[2])})"
    if k == "bind":
        return f"(.bind {omsym(e[1])} {lean_str(e[2])} {lean_args(e[3])} {lean_args(e[4])})"
    raise AssertionError(e)


def lean_args(xs) -> str:
    return "(.args [" + ", ".join(lean_expr(a) for a in xs) + "])"


def lean_cond(c) -> str:
    k = c[0]
    if k == "or":
        return f".or ({lean_cond(c[1])}) ({lean_cond(c[2])})"
    if k in ("int", "nint", "rat", "nrat", "defined", "offCutComplex"):
        return f".{k} {lean_expr(c[1])}"
    if k == "pred":
        return f".pred {omsym(c[1])} {lean_str(c[2])} {lean_args(c[3])} {lean_args(c[4])}"
    return f".{k} {lean_expr(c[1])} {lean_expr(c[2])}"


def and_list(xs: list[str]) -> str:
    xs = list(xs)
    if len(xs) <= 1:
        return "".join(xs)
    if len(xs) == 2:
        return f"{xs[0]} and {xs[1]}"
    return ", ".join(xs[:-1]) + ", and " + xs[-1]


def expr_text(e) -> str:
    """A short text of a term, for findings."""
    if e[0] in ("var", "int"):
        return str(e[1])
    if e[0] == "app2" and e[1] in ("add", "mul"):
        return f"({expr_text(e[2])} {'+' if e[1] == 'add' else '*'} {expr_text(e[3])})"
    if e[0] == "pow":
        return f"{expr_text(e[1])}^{expr_text(e[2])}"
    return "a term"


def open_math(t) -> dict:
    """A condition or term of condition-ranges.tsv as OpenMath JSON, for extra_conditions.text."""
    if not isinstance(t, list):
        s = str(t)
        return {"kind": "OMI", "integer": int(s)} if re.fullmatch(r"-?\d+", s) else {"kind": "OMV", "name": s}

    def om(name: str, *args) -> dict:
        return {"kind": "OMA", "applicant": {"kind": "OMS", "cd": "", "name": name}, "arguments": list(args)}
    if t[0] == "Sum":  # Sum[u, {i, a, b}], printed as Sum(u, i, a, b)
        t = [*t[:2], *t[2][1:]]
    h, args = t[0], [open_math(a) for a in t[1:]]
    if h == "Multiply":
        number, above, below = 1, [], []
        todo = list(t[1:])
        while todo:
            f = todo.pop(0)
            if isinstance(f, list) and f[0] == "Multiply":
                todo = f[1:] + todo
            elif isinstance(f, list) and f[0] == "Power" and str(f[2]) == "-1":
                below.append(open_math(f[1]))
            elif not isinstance(f, list) and re.fullmatch(r"-?\d+", str(f)):
                number *= int(f)
            else:
                above.append(open_math(f))
        if abs(number) != 1 or not above:
            above.insert(0, open_math(abs(number)))
        up, down = (x[0] if len(x) == 1 else om("times", *x) if x else None for x in (above, below))
        out = om("divide", up, down) if below else up
        return om("unary_minus", out) if number < 0 else out
    integers = {"kind": "OMS", "cd": "", "name": "Z"}
    if h == "Not" and t[1][0] == "IntegerQ":
        return om("notin", open_math(t[1][1]), integers)
    if h == "IntegerQ":
        return om("in", args[0], integers)
    if h == "RationalQ":
        return om("in", args[0], {**integers, "name": "Q"})
    if h == "Defined":
        return om("defined", args[0])
    if h == "OffCut":
        return om("off_cut_complex", args[0])
    if h == "D":
        return {"kind": "OMV", "name": f"{t[1]}'"}
    if t[1:] == ["x"] or (len(h) == 1 and ff(t[1]) == "Power[x, 2]"):  # a function metavariable: f(x) or f(x^2)
        return {"kind": "OMA", "applicant": {"kind": "OMV", "name": h}, "arguments": args}
    if h in ("Expon", "Coeff", "Sum", "ff") or re.fullmatch(r"[a-z]\d?", h):  # or a constant of the result, e[a, b, p]
        return {"kind": "OMA", "applicant": {"kind": "OMV", "name": h}, "arguments": args}
    if h in ("DefinedNearQ", "OpenDomainQ", "NonconstantQ"):
        return om(h[:-1].lower(), *args)
    if h == "ConstQ":
        return om("constant", *args)
    return om({"NeQ": "neq", "ApartQ": "neq", "EqQ": "eq", "GtQ": "gt", "AboveQ": "gt", "GeQ": "geq", "LtQ": "lt", "LeQ": "leq", "Or": "or",
               "Add": "plus", "Multiply": "times", "Power": "power", "Rt": "root",
               "Log": "ln", "RewritesQ": "rewrites", "PolyLog": "PolyLog", "Gamma": "Gamma", "LogGamma": "LogGamma",
               "Sin": "sin", "Cos": "cos", "Abs": "abs", "Csc": "csc", "Sinh": "sinh",
               "GCD": "gcd", "Atan2": "Atan2", "Atan": "arctan"}[h], *args)
