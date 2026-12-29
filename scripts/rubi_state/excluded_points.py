"""Points excluded by a written divisor, root or substitution."""

from __future__ import annotations

from .config import RELEASE
from .cut_terms import _LOG_OF_POWER

# Rules that hold except at isolated points (`CalculusRule.excluded`):
# legacy id -> (the expressions whose zeros the rule leaves out, why it leaves them out).
_ARGUMENT = "Add[c, Multiply[d, x]]"
_LOGARITHM = "Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]]"


_BY_PARTS_LINEAR = (
    ["Add[a, Multiply[b, x]]"],
    "RUBI integrates PolyLog[2, c (a + b x)] by parts, which leaves ln(1 - a c - b c x)/(a + b x) in "
    "the residual integral; it has no value where a + b x = 0, although the integrand has one.")


def _by_parts(section: str, function: str, factor: str) -> dict:
    """The rules for `function` (SinIntegral, SinhIntegral) that integrate by parts."""
    why = (f"RUBI integrates {function}[u] by parts, which leaves {factor}[u]/u in the residual "
           "integral; it has no value where u = 0, although the integrand has one.")
    at = {5: "Add[a, Multiply[b, x]]", **dict.fromkeys((13, 15, 17, 19, 21, 23), _ARGUMENT),
          25: _LOGARITHM, 28: _LOGARITHM}
    return {f"rubi:8 Special functions/{section}:{n}": ([e], why) for n, e in at.items()}


def _tangents(section: str, argument: str, rules: tuple) -> dict:
    """The rules with y = tan[w]/d whose integrands have values where cos[w] = 0."""
    return {f"rubi:{section}:{n}": (
        [f"Cos[{argument}]"],
        "RUBI substitutes y = tan[w]/d, and tan[w] has no value where cos[w] = 0, although the "
        "integrand can have one.") for n in rules}


def _root_ratios(section: str, argument: str, rules: tuple) -> dict:
    """The rules with y = sin[w] and a factor Cos[w]/(Sqrt[1 + Sin[w]] Sqrt[1 - Sin[w]])."""
    return {f"rubi:{section}:{n}": (
        [f"Cos[{argument}]"],
        "RUBI's result has the factor cos[w]/(Sqrt[a + b sin[w]] Sqrt[a - b sin[w]]) with a^2 = b^2, or "
        "its inverse, which changes sign and has no value where cos[w] = 0, although the integrand can "
        "have one.") for n in rules}


def _half_angles(section: str, inverse: str, factors: dict, source: str = "rubi:{}:{}") -> dict:
    """The rules for powers of a + b `inverse`[c + d x^2]: factor of the result -> rules."""
    return {source.format(section, n): (
        ["x"],
        f"RUBI's result has the factor {factor}, which has no value at x = 0, although a power of "
        f"a + b {inverse}[c + d x^2] with c^2 = 1 can have one there.")
        for factor, rules in factors.items() for n in rules}


def _double_zeros(section: str, function: str, argument: str, rules: tuple) -> dict:
    """The rules with a^2 = b^2 whose result has the denominator Sqrt[a + b sin[w]] (or csc)."""
    return {f"rubi:{section}:{n}": (
        [f"Add[a, Multiply[b, {function}[{argument}]]]"],
        f"RUBI's result has the denominator Sqrt[a + b {function.lower()}[w]] with a^2 = b^2, so it has no "
        f"value where a + b {function.lower()}[w] = 0, although the integrand can have one.") for n in rules}


def _split_roots(section: str, function: str, rule: int) -> dict:
    """The rule for a product with the factor Sqrt[c + d sin[w]] (or csc), split into c and d terms."""
    return {f"rubi:{section}:{rule}": (
        [f"Add[c, Multiply[d, {function}[Add[e, Multiply[f, x]]]]]"],
        f"RUBI writes Sqrt[c + d {function.lower()}[w]] as (c + d {function.lower()}[w])/Sqrt[c + d "
        f"{function.lower()}[w]], so the new integrals have no value where c + d {function.lower()}[w] = 0, "
        "although the integrand is 0 there.")}


def _rewritten_sums(section: str, function: str, zero: str, rules: tuple) -> dict:
    """The rules u (A + B T[w]) -> u (B + A/T[w]) T[w], also with a square: T -> rules."""
    return {f"rubi:4 Trig functions/4.7 Miscellaneous/{section}:{n}": (
        [f"{zero}[Add[a, Multiply[b, x]]]"],
        f"RUBI writes the integrand with {function}[a + b x], which has no value where "
        f"{zero}[a + b x] = 0, although the integrand can have one.") for n in rules}


def _unknown_functions(rule: str, argument: str, functions: dict) -> dict:
    """The rules u[T[w]] T'[w] and u[T[w]] T'[w]/T[w] with y = T[w]: T, T' -> rules."""
    return {rule.format(n): (
        [f"{cofactor}[{argument}]"],
        f"RUBI substitutes y = {function}[w]/d. Over ℝ, u may be defined on the values of {function} "
        f"alone; where {cofactor}[w] = 0 the new integrand u[d y] may then have no value on one side "
        "of the value of y, although the integrand has one. Over ℂ the rule also holds at these "
        "points, but the exclusion applies to the whole rule.")
        for (function, cofactor), rules in functions.items() for n in rules}


def _new_denominators(rules: dict) -> dict:
    """The rules that rewrite the integrand with a denominator that has further zeros:
    (section, denominator, the terms left out) -> rules."""
    return {f"{section}:{n}": (
        [term],
        f"RUBI's new integrals have a denominator that contains the factor {factor}; where it is 0 "
        "they have no value, although the integrand has one.")
        for (section, factor, term), ns in rules.items() for n in ns}


_ALGEBRAIC = "rubi:1 Algebraic functions/"
_TRINOMIAL = _ALGEBRAIC + "1.2 Trinomial products/"
_MISCELLANEOUS = _ALGEBRAIC + "1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions"
_D_MINUS_E_X = ("d - e x", "Add[d, Multiply[-1, e, x]]")
_A_MINUS_B_X = ("a - b x", "Add[a, Multiply[-1, b, x]]")


_INVERSE_VARIABLE = "The new integral has a power of 1/x, so the result has no value at x = 0, although the integrand can have one."
_NEW_DENOMINATOR = "The new integral divides by this term, so the result has no value at its zeros, although the integrand can have one."
_ROOT_TRINOMIAL = "RUBI's new integral has the denominator Sqrt[a + b x + c x^2]; at a double root of a + b x + c x^2 it has no value, although the integrand is 0 there."
_ROOT_BINOMIAL = "RUBI's new integral has the denominator Sqrt[a + c x^2]; if a = 0, it has no value at x = 0, although the integrand is 0 there."
_QUOTIENT = "RUBI's substitution is a quotient with this denominator; at its zeros it has no value, although the integrand has one."
EXCLUDED_POINTS = {
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:29": (["x"], "the result has the factor x^(q - 5) and the residual integral the factor x^(q - 6), where q is the degree of Px; for q < 6 they have no value at x = 0, although the integrand has one."),
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:30": (["x"], "the result has the factor x^(q - 5) and the residual integral the factor x^(q - 6), where q is the degree of Px; for q < 6 they have no value at x = 0, although the integrand has one."),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:41": (["x"], "the result has the factor x^(q - 5) and the residual integral the factor x^(q - 6), where q is the degree of Px; for q < 6 they have no value at x = 0, although the integrand has one."),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:42": (["x"], "the result has the factor x^(q - 5) and the residual integral the factor x^(q - 6), where q is the degree of Px; for q < 6 they have no value at x = 0, although the integrand has one."),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:18": (["x"], "the result and the residual integral have factors x^(q - 2 n + 1) and x^(q - 2 n), where q is the degree in x; for q < 2 n one of them has no value at x = 0, although the integrand has one."),
    "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:21": (["x"], "the result and the residual integral have factors x^(m - n + 1) and x^(m - n), where m and n are the degrees of Pm and Qn; for m < n one of them has no value at x = 0, although the integrand can have one."),
    "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:7": (["Add[Multiply[A, Add[n, Multiply[-1, 1]]], Multiply[-1, B, Power[x, n]]]"], _QUOTIENT),
    "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:8": (["Add[Multiply[A, Add[m, Multiply[-1, n], 1]], Multiply[B, Add[m, 1], Power[x, n]]]"], _QUOTIENT),
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:96": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:97": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:156": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:160": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:72": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:74": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:75": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:71": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:92": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:76": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:70": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:68": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:161": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:73": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:91": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:77": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:69": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:157": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:90": (["Add[a, Multiply[c, Power[x, 2]]]"], _ROOT_BINOMIAL),
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:95": (["Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"], _ROOT_TRINOMIAL),
    "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:47": (["Add[Power[c, 2], Multiply[Multiply[-1, Power[d, 2]], Power[x, Multiply[2, n]]]]"], _NEW_DENOMINATOR),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:85": (["Add[Power[d, 2], Multiply[Multiply[-1, Power[e, 2]], Power[x, Multiply[2, n]]]]"], _NEW_DENOMINATOR),
    "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:95": (["Add[Power[d, 2], Multiply[Multiply[-1, Power[e, 2]], Power[x, Multiply[2, n]]]]"], _NEW_DENOMINATOR),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:75": (["Add[Power[d, 2], Multiply[Multiply[-1, Power[e, 2]], Power[x, 4]]]"], _NEW_DENOMINATOR),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:107": (["Add[Power[d, 2], Multiply[Multiply[-1, Power[e, 2]], Power[x, 2]]]"], _NEW_DENOMINATOR),
    **{rule: (["x"], _INVERSE_VARIABLE) for rule in (
        "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:21",
        "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:47",
        "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:48",
        "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:51",
        "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:52",
        "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:35",
    )},
    **{rule: (["x"], "RUBI's result has x^(q - 1) or x^(2 q - 3), q being the degree of the polynomial. "
                     "Such a power has no value at x = 0, although the integrand can have one.") for rule in (
        "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.10 P(x) (a+b x^2)^p:6",
        "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 P(x) (a+b x+c x^2)^p:5",
        "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.5 P(x) (a+b x^2+c x^4)^p:8",
        "rubi@" + RELEASE + ":1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/"
        "1.2.2.5 P(x) (a+b x^2+c x^4)^p.m:8",
    )},
    **{f"rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:{n}": (
        ["x"], "RUBI's result has x^(4 p - 1). Such a power has no value at x = 0, although the integrand can have one.")
       for n in (15, 16)},
    "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:52": (
        ["x"], "RUBI's substitution divides by x, so the result has no value at x = 0, although the integrand can have one."),
    "rubi:8 Special functions/8.6 Gamma functions:20": (
        [_LOG_OF_POWER],
        "for p = 1, 2, ... the new integral has u^(p - 1), a power with a variable exponent, which has no value where "
        "u = d (a + b ln(c x^n)) is 0, although the integrand has one. These are isolated points; for any other p the "
        "integrand has no value there either."),
    **_new_denominators({
        (_TRINOMIAL + "1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p", *_D_MINUS_E_X):
            (119, 120, 126),
        (_TRINOMIAL + "1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p", *_D_MINUS_E_X):
            (1, 2, 5, 6, 12, 13, 20, 21),
        (_TRINOMIAL + "1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p",
         "d - e x^n", "Add[d, Multiply[-1, e, Power[x, n]]]"): (34,),
        ("rubi@" + RELEASE + ":1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/"
         "1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m",
         "Sqrt[a + b x + c x^2]", "Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]"): (97,),
        (_ALGEBRAIC + "1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p",
         *_A_MINUS_B_X): (8, 9),
        (_MISCELLANEOUS, "x", "x"): (1,),
        (_MISCELLANEOUS, "a e^2 - c f^2 + (b e^2 - d f^2) x",
         "Add[Multiply[a, Power[e, 2]], Multiply[-1, c, Power[f, 2]], Multiply[Add[Multiply[b, "
         "Power[e, 2]], Multiply[-1, d, Power[f, 2]]], x]]"): (3,),
        (_MISCELLANEOUS, "a c^2 + (b c^2 - d^2) x^(2 n)",
         "Add[Multiply[a, Power[c, 2]], Multiply[Add[Multiply[b, Power[c, 2]], Multiply[-1, "
         "Power[d, 2]]], Power[x, Multiply[2, n]]]]"): (5,),
        (_MISCELLANEOUS, *_A_MINUS_B_X): (6,),
        (_MISCELLANEOUS, "c - d x", "Add[c, Multiply[-1, d, x]]"): (44, 45),
        (_MISCELLANEOUS, "c - d x^n", "Add[c, Multiply[-1, d, Power[x, n]]]"): (46,),
        ("rubi@" + RELEASE + ":1 Algebraic functions/1.4 Miscellaneous/"
         "1.4.3 Miscellaneous algebraic functions.m", "c^2 - a e^2 + c d x^n",
         "Add[Power[c, 2], Multiply[-1, a, Power[e, 2]], Multiply[c, d, Power[x, n]]]"): (63,),
        (_ALGEBRAIC + "1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions",
         "c - d x^n", "Add[c, Multiply[-1, d, Power[x, n]]]"): (104,)}),
    **_unknown_functions(
        "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:{}",
        "Multiply[c, Add[a, Multiply[b, x]]]",
        {("Sin", "Cos"): (15, 19, 35, 39), ("Cos", "Sin"): (16, 20, 36, 40),
         ("Cosh", "Sinh"): (18, 22, 38, 42)}),
    **_unknown_functions(
        "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:{}",
        "Add[e, Multiply[f, x]]", {("Sin", "Cos"): (57,), ("Cos", "Sin"): (58,)}),
    **_unknown_functions(
        "rubi@" + RELEASE + ":4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:{}",
        "Add[e, Multiply[f, x]]", {("Sin", "Cos"): (59,), ("Cos", "Sin"): (60,)}),
    **_tangents(
        "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p",
        "Add[e, Multiply[f, x]]", (35, 36, 39, 58, 59, 60, 63, 64, 65)),
    **_tangents(
        "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n", "Add[c, Multiply[d, x]]",
        (17,)),
    "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:18": (
        ["Sin[Add[c, Multiply[d, x]]]"],
        "RUBI substitutes y = cot[w], and cot[w] has no value where sin[w] = 0, although the "
        "integrand can have one."),
    **_half_angles(
        "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/"
        "7.2.6 Miscellaneous inverse hyperbolic cosine", "ArcCosh",
        {"1/x": (5, 7, 10, 12, 14, 16), "x/Sqrt[d x^2]": (8,)}),
    **_half_angles(
        "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine", "ArcSin",
        {"x/(Cos[ArcSin[c + d x^2]/2] - c Sin[ArcSin[c + d x^2]/2])": (9, 14, 17, 20, 23),
         "1/x": (12, 26)}),
    **_half_angles(
        "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine", "ArcCos",
        {"1/x": (10, 11, 13, 18, 19, 21, 22, 24, 25, 27), "x/Sqrt[-d x^2]": (15,),
         "x/Sqrt[d x^2]": (16,)}),
    **{f"rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:{n}": (
        ["Cos[Add[e, Multiply[f, x]]]"],
        "RUBI's result has the factor Sqrt[Cos[e + f x]^2]/Cos[e + f x], which changes sign and has no "
        "value where Cos[e + f x] = 0, although the integrand can have one.") for n in (37, 40)},
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:18": (
        ["Add[b, Multiply[2, c, x]]"],
        "RUBI's result has the denominator b + 2*c*x, so it has no value where b + 2*c*x = 0, "
        "although the integrand has one there if a - b^2/(4*c) > 0."),
    **{f"rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:{n}": (
        ["Add[b, Multiply[2, c, x]]"],
        "RUBI's result has the factor Sqrt[(b + 2*c*x)^2]/(b + 2*c*x), which changes sign and has no "
        "value where b + 2*c*x = 0, although the integrand can have one there.") for n in (22, 23)},
    "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:32": (
        ["x"],
        "RUBI's result has the factor Sqrt[-b x^2]/(b x), which changes sign and has no value at x = 0, "
        "although ArcSin[Sqrt[1 + b x^2]]^n/Sqrt[1 + b x^2] has one there."),
    **_half_angles(
        "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine", "ArcSin",
        {"1/x": (12,)}, "rubi@" + RELEASE + ":{}.m:{}"),
    **_half_angles(
        "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine", "ArcCos",
        {"1/x": (13,)}, "rubi@" + RELEASE + ":{}.m:{}"),
    **{"rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/"
       f"1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:{n}": (
        ["x"],
        "RUBI's result has the factor x^(2 q - 3), and a power with a symbolic exponent has no value "
        "here at base 0, although the integrand has one.") for n in (30, 31)},
    **_by_parts("8.4 Trig integral functions", "SinIntegral", "Sin"),
    **_by_parts("8.5 Hyperbolic integral functions", "SinhIntegral", "Sinh"),
    "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:10": (
        ["Cos[Add[c, Multiply[d, x]]]"],
        "RUBI's result has the factor cos(c + d x)/Sqrt[cos(c + d x)^2], which changes sign and has no "
        "value where cos(c + d x) = 0, although (b sin(c + d x))^n can have one."),
    **_root_ratios("4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n", "Add[c, Multiply[d, x]]", (28,)),
    **_root_ratios("4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n",
                   "Add[e, Multiply[f, x]]", (22, 43, 51, 52, 55)),
    **_root_ratios("4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n",
                   "Add[e, Multiply[f, x]]", (24,)),
    **_double_zeros("4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n", "Sin",
                    "Add[c, Multiply[d, x]]", (13,)),
    **_double_zeros("4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n", "Sin",
                    "Add[e, Multiply[f, x]]", (4, 5, 37, 38, 39)),
    **_double_zeros("4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin)", "Sin",
                    "Add[e, Multiply[f, x]]", (15,)),
    **_double_zeros("4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m", "Csc",
                    "Add[e, Multiply[f, x]]", (6, 17, 18, 19)),
    **_double_zeros("4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n", "Csc",
                    "Add[e, Multiply[f, x]]", (4, 5)),
    **_double_zeros("4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec)", "Csc",
                    "Add[e, Multiply[f, x]]", (20,)),
    **_split_roots("4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n", "Sin", 22),
    **_split_roots("4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n", "Csc", 30),
    **_rewritten_sums("4.7.2 Tangent normalization rules", "Tan", "Cos", (7, 13, 15)),
    **_rewritten_sums("4.7.2 Tangent normalization rules", "Cot", "Sin", (8, 14, 16)),
    **_rewritten_sums("4.7.3 Secant normalization rules", "Sec", "Cos", (13, 19, 21)),
    **_rewritten_sums("4.7.3 Secant normalization rules", "Csc", "Sin", (14, 20, 22)),
    "rubi:8 Special functions/8.10 Bessel functions:3": (
        ["Add[a, Multiply[b, x]]"],
        "RUBI's result has the factor (a + b x)^(n + 1), and a power with a symbolic exponent has no "
        "value here at base 0; BesselJ[n, a + b x] has one there for n = 0, 1, …."),
    "rubi:8 Special functions/8.6 Gamma functions:8": (
        ["Add[a, Multiply[b, x]]"],
        "RUBI's residual integrals have (a + b x)^(n - 1), which has no value here where a + b x = 0, "
        "although Gamma[n, a + b x] has one there."),
    "rubi:8 Special functions/8.6 Gamma functions:23": (
        ["Add[a, Multiply[b, x]]"],
        "RUBI integrates Gamma[n, a + b x] by parts, which leaves (a + b x)^(n - 1) in the residual "
        "integral; it has no value here where a + b x = 0, although Gamma[n, a + b x] has one there "
        "for n = 1, 2, …."),
    **{f"rubi:8 Special functions/8.8 Polylogarithm function:{n}": _BY_PARTS_LINEAR
       for n in (11, 12, 13, 15, 18, 23, 24)},
    "rubi:8 Special functions/8.6 Gamma functions:18": (
        [_LOGARITHM],
        "RUBI integrates Gamma[p, u] by parts, which leaves u^(p - 1) in the residual integral; it "
        "has no value where u = 0, although Gamma[p, u] has one for p > 0."),
}
# Rubi helpers on one value, read as point heads.
