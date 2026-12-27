"""What the proof of a rule says beyond "the integral equals itself", read from the exported statement.

Read by scripts/status_inventory.py. A proof can be complete and still say less than RUBI's rule:

- the statement can say only that ∫ f = ∫ f (`restates`): RUBI's answer is the integral of a rewritten
  integrand, such as `ExpandIntegrand[f, x]`, and the statement reads the rewritten integrand as f;
- the statement can have a constant where RUBI has any function of x (`constant_functions`);
- the statement can take the rewritten integrand as any function that equals f (`assumes_expansion`):
  then it says nothing about the expansion that RUBI finds, which has to be checked for each integral.

RUBI's own rule can also have nothing to prove: some return the integral as it is (`gives_no_answer`).
All four are decided from the statement and the text of RUBI's rule, not from a list of rules.
"""

from __future__ import annotations

import re

# RUBI's names for an integral that it leaves as it is.
UNSOLVED = {"Unintegrable", "CannotIntegrate", "Integral"}
# RUBI's names for a factor that can be any function of x: u, v, w, z, and Fx, Gx, Px, …
FUNCTION_NAME = re.compile(r"[uvwz]\d?|[A-Z]x")
PATTERN_VARIABLE = re.compile(r"([A-Za-z][A-Za-z0-9]*)[_.]+")
# Tests that only a number passes, so that a variable they test is a constant.
NUMBER_TESTS = {"IntegerQ", "IntegersQ", "IGtQ", "IGeQ", "ILtQ", "ILeQ", "RationalQ", "FractionQ",
                "HalfIntegerQ", "GtQ", "GeQ", "LtQ", "LeQ"}


# --------------------------------------------------------------- RUBI's rule
# Terms are the nested lists of `status_inventory.parse_full_form`.

def _head(e):
    return e[0] if isinstance(e, list) and e else None


def _names(e) -> set[str]:
    if isinstance(e, list):
        return set().union(*(_names(a) for a in e[1:])) if len(e) > 1 else set()
    return {e.rstrip("_.")} if isinstance(e, str) else set()


def _answers(result) -> list:
    """The answers of a rule: its result without local definitions and tests, and each branch of an `If`."""
    while _head(result) in ("With", "Module", "Condition"):
        result = result[1] if result[0] == "Condition" else result[-1]
    if _head(result) == "If":
        return [a for branch in result[2:] for a in _answers(branch)]
    return [result]


def _factors(e) -> list:
    return e[1:] if _head(e) in ("Multiply", "Star") else [e]


def gives_no_answer(result) -> bool:
    """Whether every answer is an integral that RUBI leaves as it is (up to a factor)."""
    return all(any(_head(f) in UNSOLVED for f in _factors(a)) for a in _answers(result))


def exchanges_terms(result) -> bool:
    """Whether the answer is `Subst[Int[f, x], s, t]` with a term s that is not a variable: integrate,
    then write t for s in the antiderivative."""
    return any(_head(a) == "Subst" and isinstance(a[2], list) for a in _answers(result))


def function_variables(pattern, conditions) -> list[str]:
    """The pattern variables that can be any function of x: named like a function, with no `FreeQ` and
    no test that only a number passes."""
    constant: set[str] = set()

    def read(c):
        if _head(c) in ("List", "And"):
            for a in c[1:]:
                read(a)
        elif _head(c) == "FreeQ" or _head(c) in NUMBER_TESTS:
            constant.update(_names(c[1]) if _head(c) == "FreeQ" else (a.rstrip("_.") for a in c[1:] if isinstance(a, str)))

    read(conditions)
    found: list[str] = []

    def walk(e):
        if isinstance(e, list):
            for a in e:
                walk(a)
        elif isinstance(e, str) and (m := PATTERN_VARIABLE.fullmatch(e)):
            if FUNCTION_NAME.fullmatch(m[1]) and m[1] not in constant and m[1] not in found:
                found.append(m[1])

    walk(pattern)
    return found


def rule_facts(pattern, conditions, result) -> dict:
    """What `status_inventory` needs to know of a rule of RUBI."""
    return {"no_answer": gives_no_answer(result), "exchanges": exchanges_terms(result),
            "functions": function_variables(pattern, conditions)}


# -------------------------------------------------------- the exported statement

def _symbol(x: dict) -> str:
    return x.get("name", "") if x.get("kind") == "OMS" else ""


def _applied(x: dict) -> str:
    """The name of the symbol that `x` applies, or ""."""
    return _symbol(x["applicant"]) if x.get("kind") == "OMA" else ""


def only_integral(rule: dict) -> dict | None:
    """The integral `int(λx. g)` if the result of the rule is λx. int(λx. g)(x) and nothing else."""
    body = rule["replacement"]
    if body.get("kind") != "OMBIND":
        return None
    body, x = body["object"], body["variables"][0]["name"]
    if body.get("kind") != "OMA" or _applied(body["applicant"]) != "int":
        return None
    at = body["arguments"]
    return body["applicant"] if len(at) == 1 and at[0].get("kind") == "OMV" and at[0]["name"] == x else None


def _is_inverse(e, factors: list) -> bool:
    """Whether `e` is (f₁ f₂ …)⁻¹ for some of the `factors`."""
    if e[0] != "apply" or e[1] != ("symbol", "arith1", "power") or e[2][1] != ("integer", 1, "-1"):
        return False
    rest = list(factors)
    for f in (e[2][0][1] if e[2][0][0] == "times" else (e[2][0],)):
        if f not in rest:
            return False
        rest.remove(f)
    return True


def _cancel(factors: list) -> list:
    """The factors without a product and its own reciprocal."""
    for i, e in enumerate(factors):
        rest = factors[:i] + factors[i + 1:]
        if _is_inverse(e, rest):
            for f in (e[2][0][1] if e[2][0][0] == "times" else (e[2][0],)):
                rest.remove(f)
            return _cancel(rest)
    return factors


def normal(x: dict):
    """A term up to the order of factors and summands, and up to a factor written with its reciprocal."""
    kind = x.get("kind")
    if kind == "OMI":
        return "integer", 1, str(x["integer"])
    if kind == "OMV":
        return "variable", x["name"]
    if kind == "OMS":
        return "symbol", x["cd"], x["name"]
    if kind == "OMBIND":
        return "bind", tuple(v["name"] for v in x["variables"]), normal(x["object"])
    if kind != "OMA":
        raise ValueError(f"unknown term {str(x)[:200]}")
    h, args = _applied(x), [normal(a) for a in x["arguments"]]
    if h in ("times", "plus"):
        unit = ("integer", 1, "1" if h == "times" else "0")
        flat = [b for a in args for b in (a[1] if a[0] == h else (a,)) if b != unit]
        if h == "times":
            flat = _cancel(flat)
        if len(flat) == 1:
            return flat[0]
        return (h, tuple(sorted(flat, key=repr))) if flat else unit
    return "apply", normal(x["applicant"]), tuple(args)


def _powers_in_logarithms(term, x: str, inside: bool = False) -> list:
    """The largest powers with x and an exponent other than a number, in the logarithms of a `normal` term."""
    if not isinstance(term, tuple):
        return []
    if inside and term[0] == "apply" and term[1] == ("symbol", "arith1", "power") and term[2][1][0] != "integer" \
            and _contains(term, ("variable", x)):
        return [term]
    inside = inside or (term[0] == "apply" and term[1][0] == "symbol" and term[1][2] == "ln")
    return [q for a in term for q in _powers_in_logarithms(a, x, inside)]


def _contains(term, part) -> bool:
    return term == part or (isinstance(term, tuple) and any(_contains(a, part) for a in term))


def restates(rule: dict, facts: dict) -> bool:
    """Whether the statement says only that the integral equals itself. That is so if the result is the
    integral of the integrand itself. It is also so where RUBI exchanges a term in the antiderivative, if the
    integral in the result still has the term of the integrand that RUBI writes in a simpler way, next to a
    factor that takes the simplification back. Without that term the statement says what RUBI's rule says."""
    integral = only_integral(rule)
    if integral is None:
        return False
    f, g = normal(rule["pattern"]), normal(integral)
    if not facts["exchanges"] or f == g:
        return f == g
    old = _powers_in_logarithms(f, rule["pattern"]["arguments"][0]["variables"][0]["name"])
    return not old or any(_contains(g, q) for q in old)


def _variables(x) -> set[str]:
    if isinstance(x, list):
        return set().union(*map(_variables, x)) if x else set()
    if not isinstance(x, dict):
        return set()
    return ({x["name"]} if x.get("kind") == "OMV" else set()).union(*(_variables(v) for v in x.values()))


def assumes_expansion(rule: dict) -> bool:
    """Whether the statement is ∫ f = ∫ g for a function g that occurs nowhere else, with the condition
    `osr1#rewrites[f, g]` that g is f written differently."""
    integral = only_integral(rule)
    if integral is None:
        return False
    f, g = rule["pattern"]["arguments"][0], integral["arguments"][0]
    name = g["object"].get("applicant", {}) if g.get("kind") == "OMBIND" else {}
    if name.get("kind") != "OMV" or name["name"] in _variables(f):
        return False
    return any(_applied(c) == "rewrites" and [normal(a) for a in c["arguments"]] == [normal(f), normal(g)]
               for c in rule.get("conditions") or [])


def constant_functions(rule: dict, facts: dict) -> list[str]:
    """The variables that are any function of x in RUBI's rule and independent of x in the statement."""
    independent = {i["variable"] for i in rule.get("independent") or []}
    return [v for v in facts["functions"] if v in independent]
