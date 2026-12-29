"""Cuts of the literal elliptic and cubic radical formulas."""

from __future__ import annotations

from .config import RELEASE
from .cut_terms import _ARCTAN_CUT, _CUBIC, _LOG_RESULT, _NO_ROOT
from .log_cuts import _LOG_RESULT_CUTS

_1112 = "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n"
_PI = ("the result contains EllipticPi[n, phi, m], and over ℂ it has no value where 1 - n sin(phi)^2 or 1 - m sin(phi)^2 is a "
       "negative real number or 0. ")
_OUR_PI = ("EllipticPi over ℂ is the integral along a path. Mathematica's EllipticPi has more jumps, and RUBI's formula does "
           "not hold for it there, so this rule is about our function, not Mathematica's (OSR/Heads/EllipticPi.lean).")
_PI_KEPT = " The integrand can have a value there. " + _OUR_PI
# Rules with EllipticPi that leave out no branch cut, so that no other finding says whose function it is.
OUR_ELLIPTIC_PI = {"rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):39"}
_PI_AXIS = (" For a real n > 1 and |Re phi| > pi/2 the value contains a principal value.")


def _over(u: str, v: str) -> str:
    return f"Multiply[{u}, Power[{v}, -1]]"


_ABX2, _CDX2, _EFX2 = (f"Add[{p}, Multiply[{q}, Power[x, 2]]]" for p, q in ("ab", "cd", "ef"))
_SINE = "Sin[Add[e, Multiply[f, x]]]"
_ABSIN = f"Add[a, Multiply[b, {_SINE}]]"
_1135 = "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r"
_1223 = "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p"
_4121 = "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n"
_CSC, _COT = _SINE.replace("Sin", "Csc", 1), _SINE.replace("Sin", "Cot", 1)


def _lin(p: str, q: str, k: str) -> str:
    return f"Add[{p}, Multiply[{q}, {k}]]"


def _pi_two(k: str, n: str) -> list:
    """1 - sin(phi)^2, 1 - m sin(phi)^2, and 1 - n sin(phi)^2 for the amplitude
    arcsin(√((a + b) (c + d k)/((c + d) (a + b k)))), where the last has the numerator `n`."""
    det, q = "Add[Multiply[b, c], Multiply[-1, a, d]]", _lin("a", "b", k)
    return [_over(f"Multiply[-1, {det}, Add[1, Multiply[-1, {k}]]]", f"Multiply[Add[c, d], {q}]"),
            _over(f"Multiply[{det}, Add[1, {k}]]", f"Multiply[Add[c, Multiply[-1, d]], {q}]"),
            _over(f"Multiply[-1, {det}]", f"Multiply[d, {q}]") if n == "d" else
            _over(f"Multiply[{det}, {k}]", f"Multiply[c, {q}]")]


_PI_ROOTS = ("Listed are 1 - sin(phi)^2, which is under the root in the derivative of the arcsin, 1 - m sin(phi)^2, and "
             "1 - n sin(phi)^2, as quotients. ")
_DEFGHI = "Add[Multiply[e, f], Multiply[-1, d, g]]"


def _pi_quadratic(b: str, s: str) -> list:
    """The cuts of 1.2.1.3 #161 and 1.1.2.9 #162 with the root `s`; `b` gives b + s for # = s."""
    plus, minus = b.replace("#", s), b.replace("#", f"Multiply[-1, {s}]")
    dx = "Add[d, Multiply[e, x]]"
    return [f"Add[{minus}, Multiply[2, c, x]]",
            _over(f"Multiply[{_DEFGHI}, Add[{plus}, Multiply[2, c, x]]]",
                  f"Multiply[Add[Multiply[2, c, f], Multiply[-1, g, {plus}]], {dx}]"),
            _over(f"Multiply[{_DEFGHI}, Add[Multiply[2, a], Multiply[{plus}, x]]]",
                  f"Multiply[Add[Multiply[{plus}, f], Multiply[-1, 2, a, g]], {dx}]"),
            _over(f"Multiply[-1, {_DEFGHI}]", f"Multiply[g, {dx}]")]


def _pi_quartic(b: str) -> list:
    """The cuts of 1.2.2.7 #13 to #16, #31, and #32: the quartic is a + b x^2 + c x^4."""
    s = f"Add[a, {b}Multiply[c, Power[x, 4]]]"
    square = "Multiply[a, Power[Add[1, Multiply[B, Power[A, -1], Power[x, 2]]], 2]]"
    factors = "Multiply[Add[d, Multiply[e, Power[x, 2]]], Add[Multiply[a, e], Multiply[c, d, Power[x, 2]]]]"
    return ["Add[1, Multiply[B, Power[A, -1], Power[x, 2]]]", _over(s, square),
            _over(factors, f"Multiply[d, e, {square}]"), _over(factors, f"Multiply[d, e, {s}]")]


def _signed(sign: str, u: str) -> str:
    return f"Multiply[{sign}{u}]" if sign else u


def _cubic(s: str, r: str, sign: str) -> list:
    """The cuts of 1.1.3.1 #57 and #58 and 1.1.3.7 #38 and #40: Y and X in OSR/Toolkit/EllipticCubic.lean."""
    y, root = f"Multiply[{r}, x]", _signed(sign, "Rt[3, 2]")
    square = f"Power[Add[Multiply[Add[1, {root}], {s}], {y}], 2]"
    q = f"Add[Power[{s}, 2], Multiply[-1, {r}, {s}, x], Multiply[Power[{r}, 2], Power[x, 2]]]"
    return [_over(q, square), _over(f"Multiply[{sign}{s}, Add[{s}, {y}]]", square)]


_1227 = "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p"
_1213 = "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p"
_1129 = "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p"
_4522, _4521, _4511 = ("4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n",
                       "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n",
                       "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n")
_4123 = "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n"
_CSC_CX = "Csc[Add[c, Multiply[d, x]]]"
_1131, _1137 = ("1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p",
                "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p")


RADICAL_CUTS = {
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:16": (
        [], ["Add[1, Multiply[-1, Power[Multiply[Add[b, Multiply[2, c, x]], Power[Multiply[2, Sqrt[c], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], -1]], 2]]]"],
        "the result contains arctanh(z), which has no value where 1 - z^2 is a negative real number or 0, although the integrand has a "
        "value there.", ""),
    "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:17": (
        [], ["Add[1, Power[Multiply[Add[b, Multiply[2, c, x]], Power[Multiply[2, Sqrt[Multiply[-1, c]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], -1]], 2]]"], _ARCTAN_CUT),
    **{rule: ([], cuts, _LOG_RESULT) for cuts, rules in _LOG_RESULT_CUTS for rule in rules},
    **{f"rubi:{_1131}:{n}": ([], _cubic("s[b, a]", "r[b, a]", g), _CUBIC, _NO_ROOT) for n, g in ((57, ""), (58, "-1, "))},
    **{f"rubi:{_1137}:{n}": ([], _cubic("s[d, c]", f"Multiply[s[d, c], Multiply[Add[1, {_signed(g, 'Rt[3, 2]')}], d, Power[c, -1]]]", h),
                             _CUBIC, _NO_ROOT) for n, g, h in ((38, "-1, ", ""), (40, "", "-1, "))},
}


ELLIPTIC_CUTS = {
    **{f"rubi:{path}:{i}": ([], _pi_two(k, n), _PI + _PI_ROOTS + "The result also contains the roots of the first two.", _PI_KEPT)
       for path, i, k, n in ((_4522, 33, _CSC, "d"), (_4123, 18, _SINE, "c"), (_4521, 34, _CSC, "c"), (_4121, 78, _SINE, "d"))},
    **{f"rubi:{path}:{i}": ([], [f"Multiply[-1, Power[{_COT}, 2]]", _over(_lin(p, q, _CSC), "Add[a, b]"),
                                  _over(_lin(r, s, _CSC), "Add[c, d]")],
                             _PI + "The last two terms listed are 1 - m sin(phi)^2 and 1 - n sin(phi)^2. The result also contains "
                             "√(-cot(e + f x)^2), and -cot(e + f x)^2 is the first.", _PI_KEPT)
       for path, i, p, q, r, s in ((_4522, 24, *"abcd"), (_4123, 10, *"badc"))},
    f"rubi:{_4121}:75": ([], [
        f"Add[1, {_CSC}]", f"Add[1, Multiply[-1, {_CSC}]]",
        _over(f"Multiply[c, Add[1, Multiply[-1, {_CSC}]]]", "Add[c, d]"),
        _over(f"Multiply[c, Add[1, {_CSC}]]", "Add[c, Multiply[-1, d]]"), _over(f"Multiply[-1, c, {_CSC}]", "d")],
        _PI + "The last three terms listed are 1 - sin(phi)^2, 1 - m sin(phi)^2, and 1 - n sin(phi)^2. The result also contains "
        "the roots of the first two terms listed.", _PI_KEPT),
    f"rubi:{_4121}:76": ([], [
        _over(f"Multiply[c, Add[1, Multiply[-1, {_CSC}]]]", "Add[c, d]"),
        _over(f"Multiply[c, Add[1, {_CSC}]]", "Add[c, Multiply[-1, d]]"), _over(f"Multiply[-1, c, {_CSC}]", "d")],
        _PI + _PI_ROOTS + "The result also contains the roots of the first two.", _PI_KEPT),
    f"rubi:{_4511}:14": ([], [
        _over(f"Multiply[-1, b, Add[1, Multiply[-1, {_CSC_CX}]]]", _lin("a", "b", _CSC_CX)),
        _over(f"Multiply[b, Add[1, {_CSC_CX}]]", _lin("a", "b", _CSC_CX)),
        _over(f"Multiply[b, {_CSC_CX}]", _lin("a", "b", _CSC_CX))],
        _PI + _PI_ROOTS + "The result also contains the roots of the first two.", _PI_KEPT),
    f"rubi:{_4511}:18": ([], [
        _over(f"Multiply[b, Add[1, Multiply[-1, {_CSC_CX}]]]", "Add[a, b]"),
        _over(f"Multiply[-1, b, Add[1, {_CSC_CX}]]", "Add[a, Multiply[-1, b]]"), _over(f"Multiply[-1, b, {_CSC_CX}]", "a")],
        _PI + _PI_ROOTS + "The result also contains the roots of the first two.", _PI_KEPT),
    f"rubi:{_1213}:161": ([], _pi_quadratic("Add[b, #]", "Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]"),
                         _PI + "The last three terms listed are 1 - sin(phi)^2, 1 - m sin(phi)^2, and 1 - n sin(phi)^2 as quotients. "
                         "The result also contains the roots of the first three.", _PI_KEPT),
    f"rubi:{_1129}:162": ([], _pi_quadratic("#", "Rt[Multiply[-4, a, c], 2]"),
                         _PI + "The last three terms listed are 1 - sin(phi)^2, 1 - m sin(phi)^2, and 1 - n sin(phi)^2 as quotients. "
                         "The result also contains the roots of the first three.", _PI_KEPT),
    **{rule: ([], _pi_quartic(b), _PI + f"With S = {w}, the terms 1 - m sin(phi)^2 and 1 - n sin(phi)^2 are S/(a (1 + B x^2/A)^2) and "
              "(d + e x^2) (a e + c d x^2)/(a d e (1 + B x^2/A)^2), and the result also contains the root of the first one. The "
              f"arctan in phi jumps where 1 + B x^2/A is a negative real number, and the {g} in the result where "
              "(d + e x^2) (a e + c d x^2)/(d e S) is one.", _PI_KEPT + _PI_AXIS)
       for rule, b, w, g in (
           *((f"rubi@{RELEASE}:{_1227}.m:{n}", "Multiply[b, Power[x, 2]], ", "a + b x^2 + c x^4", g)
             for n, g in ((13, "arctan"), (15, "arctanh"))),
           *((f"rubi@{RELEASE}:{_1227}.m:{n}", "", "a + c x^4", g) for n, g in ((14, "arctan"), (16, "arctanh"))),
           (f"rubi:{_1227}:31", "Multiply[b, Power[x, 2]], ", "a + b x^2 + c x^4", "arctan"),
           (f"rubi:{_1227}:32", "", "a + c x^4", "arctan"))},
    f"rubi:{_1135}:17": ([], [_over(_ABX2, "a")], _PI + "The first of these terms is (a + b x^2)/a.", _PI_KEPT),
    f"rubi:{_1135}:19": ([], [
        "Add[1, Multiply[d, Power[c, -1], Power[x, 2]]]", _over(f"Multiply[c, {_ABX2}]", f"Multiply[a, {_CDX2}]"),
        _over(f"Multiply[c, {_EFX2}]", f"Multiply[e, {_CDX2}]")],
        _PI + "These terms are c (a + b x^2)/(a (c + d x^2)) and c (e + f x^2)/(e (c + d x^2)), and the result also contains the "
        "root of the second one. The arctan in the result jumps where 1 + d x^2/c is a negative real number.", _PI_KEPT),
    f"rubi:{_1223}:98": ([], [_over("Add[d, Multiply[e, Power[x, 2]]]", "d")],
                         _PI + "The first of these terms is (d + e x^2)/d.", _PI_KEPT),
    **{f"rubi:{_4121}:{n}": ([], [_over(_ABSIN, s)], _PI + f"The first of these terms is (a + b sin(e + f x))/({w}).",
                             _PI_KEPT + _PI_AXIS)
       for n, s, w in ((72, "Add[a, b]", "a + b"), (73, "Add[a, Multiply[-1, b]]", "a - b"))},
}
