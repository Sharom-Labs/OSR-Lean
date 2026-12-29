"""Cuts from scaling or normalizing polynomial and trigonometric powers."""

from __future__ import annotations

from .cut_terms import _FIXED_POWER, _NO_POWER, _TAKEN_OUT

NORMALIZED_POWER_CUTS = {f"{path}:{n}": ([], cuts, _TAKEN_OUT, extent) for path, extent, rules in (
    ("rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent", _NO_POWER, (
        (10, ["x", "Add[1, Multiply[c, x, Power[d, -1]]]"]),
        (34, ["x", "Add[1, Multiply[Power[a, 2], Power[x, 2]]]"]),
        (49, ["x", "Add[1, Multiply[c, Power[Multiply[d, x], -1]]]"]),
        (52, ["Add[1, Multiply[d, Power[Multiply[c, x], -1]]]"]),
        (54, ["Add[1, Multiply[d, Power[Multiply[c, x], -1]]]"]),
        (64, ["x", "Add[1, Multiply[1, Power[Multiply[Power[a, 2], Power[x, 2]], -1]]]"]),
        (69, ["Add[1, Multiply[1, Power[Multiply[Power[a, 2], Power[x, 2]], -1]]]"]),
    )),
    ("rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent", _NO_POWER, (
        (12, ["x", "Add[1, Multiply[Multiply[c, x], Power[d, -1]]]"]),
        (37, ["x", "Add[1, Multiply[Multiply[-1, a], x]]", "Add[1, Multiply[a, x]]"]),
        (38, ["x", "Add[1, Multiply[Multiply[c, Power[x, 2]], Power[d, -1]]]"]),
        (54, ["x", "Add[1, Multiply[c, Power[Multiply[d, x], -1]]]"]),
        (70, ["x", "Add[1, Multiply[Multiply[-1, 1], Power[Multiply[Power[a, 2], Power[x, 2]], -1]]]"]),
        (77, ["Add[Add[-1, Multiply[a, c]], Multiply[Multiply[b, c], x]]"]),
        (79, ["Add[Add[-1, Multiply[a, c]], Multiply[Multiply[b, c], x]]"]),
        (80, ["Add[Add[-1, a], Multiply[b, x]]", "Add[Add[1, Multiply[-1, a]], Multiply[Multiply[-1, b], x]]"]),
    )),
    ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m", _NO_POWER, (
        (39, ["x", "Add[1, Multiply[Multiply[-1, Power[a, 2]], Power[x, 2]]]"]),
        (40, ["x", "Add[1, Multiply[Multiply[-1, Power[a, 2]], Power[x, 2]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions", _NO_POWER, (
        (105, ["x", "Add[c, Multiply[Multiply[-1, d], Power[x, n]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p", _NO_POWER, (
        (6, ["x"]),
        (11, ["x"]),
        (13, ["x"]),
        (17, ["Add[Multiply[a1, a2], Multiply[Multiply[b1, b2], Power[x, Multiply[2, n]]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p", _NO_POWER, (
        (2, ["x"]),
        (3, ["x"]),
        (5, ["x"]),
        (6, ["x"]),
    )),
    ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.1 (a x^q+b x^n+c x^(2 n-q))^p", _NO_POWER, (
        (3, ["x", "Add[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]"]),
        (5, ["x", "Add[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]"]),
        (8, ["x", "Add[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p", _NO_POWER, (
        (4, ["x", "Add[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]"]),
        (20, ["x", "Add[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p", _NO_POWER, (
        (9, ["x", "Add[Add[a, Multiply[b, Power[x, Add[k, Multiply[-1, j]]]]], Multiply[c, Power[x, Multiply[2, Add[k, Multiply[-1, j]]]]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p", _NO_POWER, (
        (5, ["Add[Multiply[3, a], Multiply[Multiply[-1, b], x]]", "Add[Multiply[3, a], Multiply[Multiply[2, b], x]]"]),
    )),
    ("rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p", _NO_POWER, (
        (2, ["Add[Multiply[3, a], Multiply[Multiply[-1, b], x]]", "Add[Multiply[3, a], Multiply[Multiply[2, b], x]]"]),
    )),
    ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m", _NO_POWER, (
        (9, ["Add[A, Multiply[B, Power[x, 2]]]", "Add[Multiply[a, Power[A, -1]], Multiply[Multiply[c, Power[x, 2]], Power[B, -1]]]"]),
        (10, ["Add[A, Multiply[B, Power[x, 2]]]", "Add[Multiply[a, Power[A, -1]], Multiply[Multiply[c, Power[x, 2]], Power[B, -1]]]"]),
    )),
    ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m", _NO_POWER, (
        (13, ["Add[b, Multiply[c, Power[x, 2]]]", "Multiply[d, x]"]),
        (43, ["Add[1, Multiply[Multiply[Multiply[2, c], Power[x, 2]], Power[Add[b, Rt[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 2]], -1]]]", "Add[1, Multiply[Multiply[Multiply[2, c], Power[x, 2]], Power[Add[b, Multiply[-1, Rt[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 2]]], -1]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p", _NO_POWER, (
        (3, ["x"]),
    )),
    ("rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions", _NO_POWER, (
        (1, ["Add[a, Multiply[b, x]]"]),
        (2, ["Add[a, Multiply[b, x]]"]),
        (3, ["Add[a, Multiply[b, Power[x, n]]]"]),
        (4, ["Add[1, Multiply[Multiply[b, Power[x, n]], Power[a, -1]]]"]),
        (13, ["Add[a, Multiply[b, Power[x, n]]]", "Add[c, Multiply[d, Power[x, n]]]"]),
        (23, ["Add[a, Multiply[b, Power[x, n]]]", "Add[c, Multiply[d, Power[x, n]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q", _NO_POWER, (
        (44, ["Add[a, Multiply[b, x]]", "Add[c, Multiply[d, x]]", "Add[e, Multiply[f, x]]", "Add[g, Multiply[h, x]]"]),
    )),
    ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m", _NO_POWER, (
        (18, ["Add[a, Multiply[Multiply[-1, b], Power[x, n]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.5 P(x) (a+b x)^m (c+d x)^n", _NO_POWER, (
        (2, ["Add[Multiply[a, c], Multiply[Multiply[b, d], Power[x, 2]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.6 P(x) (a+b x)^m (c+d x)^n (e+f x)^p", _NO_POWER, (
        (2, ["Add[Multiply[a, c], Multiply[Multiply[b, d], Power[x, 2]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p", _NO_POWER, (
        (15, ["Add[Multiply[a1, a2], Multiply[Multiply[b1, b2], Power[x, Multiply[2, n]]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p", _NO_POWER, (
        (7, ["Add[Coeff[Px, x, 2], Multiply[Coeff[Px, x, 3], x]]", "Add[Coeff[Px, x, 1], Multiply[Coeff[Px, x, 3], Power[x, 2]]]"]),
        (10, ["Add[Add[Add[Power[Coeff[Px, x, 2], 3], Multiply[Multiply[Multiply[Multiply[-1, 4], Coeff[Px, x, 1]], Coeff[Px, x, 2]], Coeff[Px, x, 3]]], Multiply[Multiply[9, Coeff[Px, x, 0]], Power[Coeff[Px, x, 3], 2]]], Multiply[Multiply[Coeff[Px, x, 3], Add[Power[Coeff[Px, x, 2], 2], Multiply[Multiply[Multiply[-1, 3], Coeff[Px, x, 1]], Coeff[Px, x, 3]]]], x]]", "Add[Add[Multiply[Coeff[Px, x, 1], Coeff[Px, x, 2]], Multiply[Multiply[Multiply[-1, 9], Coeff[Px, x, 0]], Coeff[Px, x, 3]]], Multiply[Multiply[2, Add[Power[Coeff[Px, x, 2], 2], Multiply[Multiply[Multiply[-1, 3], Coeff[Px, x, 1]], Coeff[Px, x, 3]]]], x]]"]),
        (1, ["x", "Add[Add[Coeff[Px, x, 1], Multiply[Coeff[Px, x, 2], x]], Multiply[Coeff[Px, x, 3], Power[x, 2]]]"]),
        (19, ["Add[Add[Add[Power[c, 3], Multiply[Multiply[Multiply[Multiply[-1, 4], b], c], d]], Multiply[Multiply[9, a], Power[d, 2]]], Multiply[Multiply[d, Add[Power[c, 2], Multiply[Multiply[Multiply[-1, 3], b], d]]], x]]", "Add[Add[Multiply[b, c], Multiply[Multiply[Multiply[-1, 9], a], d]], Multiply[Multiply[2, Add[Power[c, 2], Multiply[Multiply[Multiply[-1, 3], b], d]]], x]]"]),
    )),
    ("rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p", _NO_POWER, (
        (1, ["x", "Add[Add[Add[Coeff[Px, x, 1], Multiply[Coeff[Px, x, 2], x]], Multiply[Coeff[Px, x, 3], Power[x, 2]]], Multiply[Coeff[Px, x, 4], Power[x, 3]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification", _NO_POWER, (
        (70, ["Add[a, Multiply[b, x]]"]),
        (123, ["Add[a, Multiply[b, Power[x, 2]]]"]),
    )),
    ("rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n", _NO_POWER, (
        (11, ["Sin[Add[Multiply[2, e], Multiply[Multiply[2, f], x]]]"]),
    )),
    ("rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n", _NO_POWER, (
        (24, ["Cos[Add[e, Multiply[f, x]]]", "Sin[Add[e, Multiply[f, x]]]"]),
        (25, ["Cos[Add[e, Multiply[f, x]]]", "Sin[Add[e, Multiply[f, x]]]"]),
        (26, ["Multiply[b, Sin[Add[e, Multiply[f, x]]]]"]),
    )),
    ("rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m", _NO_POWER, (
        (24, ["Cos[Add[e, Multiply[f, x]]]", "Sin[Add[e, Multiply[f, x]]]"]),
        (25, ["Cos[Add[e, Multiply[f, x]]]", "Sin[Add[e, Multiply[f, x]]]"]),
    )),
    ("rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n", _NO_POWER, (
        (31, ["Csc[Add[e, Multiply[f, x]]]"]),
        (37, ["Sin[Add[e, Multiply[f, x]]]"]),
        (38, ["Multiply[g, Csc[Add[e, Multiply[f, x]]]]", "Add[b, Multiply[a, Csc[Add[e, Multiply[f, x]]]]]"]),
    )),
    ("rubi:4 Trig functions/4.3 Tangent/4.3.2.3 (g tan)^p (a+b tan)^m (c+d tan)^n", _NO_POWER, (
        (7, ["Cot[Add[e, Multiply[f, x]]]"]),
    )),
    ("rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m", _NO_POWER, (
        (5, ["Sin[Add[e, Multiply[f, x]]]", "Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]"]),
    )),
    ("rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n", _NO_POWER, (
        (40, ["Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]", "Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]]"]),
        (41, ["Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]", "Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]]"]),
    )),
    ("rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p", _NO_POWER, (
        (9, ["Add[1, Multiply[-1, 1, Power[Multiply[Power[E, Multiply[2, a, d]], Power[x, Multiply[2, b, d]]], -1]]]", "x"]),
        (10, ["Add[1, Multiply[1, Power[Multiply[Power[E, Multiply[2, a, d]], Power[x, Multiply[2, b, d]]], -1]]]", "x"]),
        (19, ["Add[1, Multiply[-1, 1, Power[Multiply[Power[E, Multiply[2, a, d]], Power[x, Multiply[2, b, d]]], -1]]]", "x"]),
        (20, ["Add[1, Multiply[1, Power[Multiply[Power[E, Multiply[2, a, d]], Power[x, Multiply[2, b, d]]], -1]]]", "x"]),
        (37, ["Add[1, Multiply[Power[E, Multiply[-2, a, d]], Power[x, Multiply[-2, b, d]]]]", "x"]),
        (38, ["Add[1, Multiply[-1, Power[E, Multiply[-2, a, d]], Power[x, Multiply[-2, b, d]]]]", "x"]),
        (43, ["Add[1, Multiply[Power[E, Multiply[-2, a, d]], Power[x, Multiply[-2, b, d]]]]", "x"]),
        (44, ["Add[1, Multiply[-1, Power[E, Multiply[-2, a, d]], Power[x, Multiply[-2, b, d]]]]", "x"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p", _FIXED_POWER, (
        (9, ["Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"]),
        (27, ["Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"]),
        (31, ["Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"]),
    )),
    ("rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n", _NO_POWER, (
        (46, ["Multiply[d, Sec[Add[e, Multiply[f, x]]]]"]),
    )),
    ) for n, cuts in rules}
