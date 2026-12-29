"""Cuts from factoring powers of binomials, trinomials and trigonometric terms."""

from __future__ import annotations

from .cut_terms import _NO_POWER, _TAKEN_OUT

BINOMIAL_POWER_CUTS = {f"{path}:{n}": ([], cuts, _TAKEN_OUT, extent) for path, extent, rules in (
    ("rubi:9 Miscellaneous/9.4 Miscellaneous integration rules", _NO_POWER, (
        (12, ["x", "Add[1, Multiply[Multiply[a, Power[x, Multiply[-1, n]]], Power[b, -1]]]"]),
        (16, ["Add[b, Multiply[Multiply[2, c], Power[x, n]]]"]),
    )),
    ("rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p", _NO_POWER, (
        (3, ["Add[b, Multiply[Multiply[2, c], Power[Sin[Add[d, Multiply[e, x]]], n]]]"]),
        (4, ["Add[b, Multiply[Multiply[2, c], Power[Cos[Add[d, Multiply[e, x]]], n]]]"]),
        (7, ["Add[b, Multiply[Multiply[2, c], Power[Sin[Add[d, Multiply[e, x]]], n]]]"]),
        (8, ["Add[b, Multiply[Multiply[2, c], Power[Cos[Add[d, Multiply[e, x]]], n]]]"]),
        (13, ["Add[b, Multiply[Multiply[2, c], Power[Sin[Add[d, Multiply[e, x]]], n]]]"]),
        (14, ["Add[b, Multiply[Multiply[2, c], Power[Cos[Add[d, Multiply[e, x]]], n]]]"]),
        (19, ["Add[b, Multiply[Multiply[2, c], Power[Sin[Add[d, Multiply[e, x]]], n]]]"]),
        (20, ["Add[b, Multiply[Multiply[2, c], Power[Cos[Add[d, Multiply[e, x]]], n]]]"]),
        (25, ["Add[b, Multiply[Multiply[2, c], Power[Sin[Add[d, Multiply[e, x]]], n]]]"]),
        (26, ["Add[b, Multiply[Multiply[2, c], Power[Cos[Add[d, Multiply[e, x]]], n]]]"]),
        (31, ["Add[b, Multiply[Multiply[2, c], Sin[Add[d, Multiply[e, x]]]]]"]),
        (32, ["Add[b, Multiply[Multiply[2, c], Cos[Add[d, Multiply[e, x]]]]]"]),
    )),
    ("rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p", _NO_POWER, (
        (3, ["Add[b, Multiply[Multiply[2, c], Power[Tan[Add[d, Multiply[e, x]]], n]]]"]),
        (4, ["Add[b, Multiply[Multiply[2, c], Power[Cot[Add[d, Multiply[e, x]]], n]]]"]),
        (11, ["Add[b, Multiply[Multiply[2, c], Power[Tan[Add[d, Multiply[e, x]]], n]]]"]),
        (12, ["Add[b, Multiply[Multiply[2, c], Power[Cot[Add[d, Multiply[e, x]]], n]]]"]),
        (17, ["Add[b, Multiply[Multiply[2, c], Power[Tan[Add[d, Multiply[e, x]]], n]]]"]),
        (18, ["Add[b, Multiply[Multiply[2, c], Power[Cot[Add[d, Multiply[e, x]]], n]]]"]),
        (21, ["Add[b, Multiply[Multiply[2, c], Tan[Add[d, Multiply[e, x]]]]]"]),
        (22, ["Add[b, Multiply[Multiply[2, c], Cot[Add[d, Multiply[e, x]]]]]"]),
    )),
    ("rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p", _NO_POWER, (
        (3, ["Add[b, Multiply[Multiply[2, c], Power[Sec[Add[d, Multiply[e, x]]], n]]]"]),
        (4, ["Add[b, Multiply[Multiply[2, c], Power[Csc[Add[d, Multiply[e, x]]], n]]]"]),
        (7, ["Add[b, Multiply[Multiply[2, c], Power[Sec[Add[d, Multiply[e, x]]], n]]]"]),
        (8, ["Add[b, Multiply[Multiply[2, c], Power[Csc[Add[d, Multiply[e, x]]], n]]]"]),
        (13, ["Add[b, Multiply[Multiply[2, c], Sec[Add[d, Multiply[e, x]]]]]"]),
        (14, ["Add[b, Multiply[Multiply[2, c], Csc[Add[d, Multiply[e, x]]]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q", _NO_POWER, (
        (43, ["Add[1, Multiply[Multiply[d, Power[c, -1]], Power[x, 2]]]"]),
        (48, ["Add[1, Multiply[Multiply[b, Power[a, -1]], Power[x, 2]]]"]),
        (57, ["x", "Add[d, Multiply[c, Power[x, n]]]"]),
    )),
    ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m", _NO_POWER, (
        (4, ["Add[f, Multiply[g, x]]"]),
    )),
    ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m", _NO_POWER, (
        (3, ["Add[f, Multiply[g, x]]"]),
    )),
    ("rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p", _NO_POWER, (
        (16, ["Add[1, Multiply[Multiply[g, Power[f, -1]], Power[x, 2]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions", _NO_POWER, (
        (16, ["Add[Add[a, Multiply[b, x]], Multiply[c, Power[x, 2]]]"]),
        (17, ["Add[a, Multiply[c, Power[x, 2]]]"]),
        (18, ["Add[Add[a, Multiply[b, x]], Multiply[c, Power[x, 2]]]"]),
        (19, ["Add[a, Multiply[c, Power[x, 2]]]"]),
        (47, ["x"]),
    )),
    ("rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p", _NO_POWER, (
        (22, ["Add[1, Multiply[Power[c, 2], Power[x, 2]]]"]),
        (36, ["Add[1, Multiply[Power[c, 2], Power[x, 2]]]"]),
        (88, ["Add[1, Multiply[Power[c, 2], Power[x, 2]]]"]),
        (100, ["Add[1, Multiply[Power[c, 2], Power[x, 2]]]"]),
    )),
    ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m", _NO_POWER, (
        (3, ["Add[c, Multiply[d, x]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p", _NO_POWER, (
        (31, ["Add[1, Multiply[Multiply[d, x], Power[c, -1]]]", "Multiply[Add[c, Multiply[Multiply[-1, d], x]], Power[c, -1]]", "Add[Multiply[a, Power[c, -1]], Multiply[Multiply[b, x], Power[d, -1]]]"]),
        (32, ["Add[1, Multiply[Multiply[d, x], Power[c, -1]]]", "Add[Multiply[a, Power[c, -1]], Multiply[Multiply[b, x], Power[d, -1]]]"]),
        (59, ["Add[Multiply[-1, a], Multiply[Multiply[-1, b], Power[x, 2]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p", _NO_POWER, (
        (135, ["Add[1, Multiply[Multiply[d, x], Power[c, -1]]]", "Add[1, Multiply[Multiply[Multiply[-1, d], x], Power[c, -1]]]"]),
        (136, ["Add[c, Multiply[d, x]]", "Add[Multiply[a, Power[c, -1]], Multiply[Multiply[b, x], Power[d, -1]]]"]),
        (148, ["Add[Multiply[-1, a], Multiply[Multiply[-1, b], Power[x, 2]]]"]),
        (170, ["Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"]),
    )),
    ("rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p", _NO_POWER, (
        (13, ["Add[1, Multiply[Multiply[e, Power[d, -1]], Power[x, 2]]]"]),
    )),
    ("rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p", _NO_POWER, (
        (42, ["Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"]),
        (56, ["Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"]),
        (108, ["Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"]),
        (120, ["Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p", _NO_POWER, (
        (13, ["Add[Multiply[Multiply[Multiply[-1, c], x], Power[b, -1]], Multiply[Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]], Power[Power[b, 2], -1]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (a+b x+c x^2)^p (d+e x+f x^2)^q", _NO_POWER, (
        (2, ["Add[Add[d, Multiply[e, x]], Multiply[f, Power[x, 2]]]"]),
    )),
    ("rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n", _NO_POWER, (
        (22, ["Add[Multiply[a, Power[Add[a, b], -1]], Multiply[Multiply[b, Power[Add[a, b], -1]], Sin[Add[c, Multiply[d, x]]]]]"]),
        (26, ["Add[Multiply[a, Power[Add[a, b], -1]], Multiply[Multiply[b, Power[Add[a, b], -1]], Sin[Add[c, Multiply[d, x]]]]]"]),
    )),
    ("rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n", _NO_POWER, (
        (12, ["Cos[Add[e, Multiply[f, x]]]", "Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]"]),
        (74, ["Add[Multiply[c, Power[Add[c, d], -1]], Multiply[Multiply[d, Power[Add[c, d], -1]], Sin[Add[e, Multiply[f, x]]]]]"]),
        (77, ["Multiply[Multiply[-1, b], Sin[Add[e, Multiply[f, x]]]]"]),
        (79, ["Add[Multiply[-1, c], Multiply[Multiply[-1, d], Sin[Add[e, Multiply[f, x]]]]]"]),
        (84, ["Multiply[Multiply[-1, d], Sin[Add[e, Multiply[f, x]]]]"]),
        (86, ["Add[Multiply[-1, a], Multiply[Multiply[-1, b], Sin[Add[e, Multiply[f, x]]]]]"]),
        (98, ["Sin[Add[e, Multiply[f, x]]]", "Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]]"]),
        (99, ["Cos[Add[e, Multiply[f, x]]]", "Add[d, Multiply[c, Cos[Add[e, Multiply[f, x]]]]]"]),
    )),
    ("rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin)", _NO_POWER, (
        (30, ["Multiply[Multiply[-1, b], Sin[Add[e, Multiply[f, x]]]]"]),
        (32, ["Add[Multiply[-1, c], Multiply[Multiply[-1, d], Sin[Add[e, Multiply[f, x]]]]]"]),
    )),
    ("rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p", _NO_POWER, (
        (9, ["Add[1, Multiply[Multiply[b, Power[Sin[Add[e, Multiply[f, x]]], 2]], Power[a, -1]]]"]),
        (13, ["Add[1, Multiply[Multiply[b, Power[Sin[Add[e, Multiply[f, x]]], 2]], Power[a, -1]]]"]),
    )),
    ("rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n", _NO_POWER, (
        (21, ["Multiply[g, Cos[Add[e, Multiply[f, x]]]]", "Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]"]),
        (74, ["Sin[Add[e, Multiply[f, x]]]"]),
        (75, ["Cos[Add[e, Multiply[f, x]]]"]),
    )),
    ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m", _NO_POWER, (
        (29, ["x"]),
        (34, ["Multiply[a, x]"]),
        (35, ["Multiply[a, x]"]),
        (36, ["Multiply[a, x]"]),
        (38, ["x"]),
        (39, ["x"]),
    )),
    ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m", _NO_POWER, (
        (80, ["x", "Add[d, Multiply[c, Power[x, n]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p", _NO_POWER, (
        (12, ["x", "Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, j]]]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p", _NO_POWER, (
        (15, ["x", "Px[x]"]),
        (16, ["x", "Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]]]"]),
    )),
    ("rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p", _NO_POWER, (
        (12, ["x"]),
    )),
    ("rubi:9 Miscellaneous/9.1 Integrand simplification rules", _NO_POWER, (
        (14, ["x"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r", _NO_POWER, (
        (2, ["x"]),
    )),
    ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m", _NO_POWER, (
        (73, ["x", "Add[d, Multiply[c, Power[x, n]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p", _NO_POWER, (
        (20, ["x", "Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, j]]]]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q", _NO_POWER, (
        (9, ["x", "Add[a, Multiply[b, Power[x, n]]]"]),
    )),
    ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m", _NO_POWER, (
        (95, ["x"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p", _NO_POWER, (
        (86, ["Add[v0, Multiply[v1, x]]"]),
        (60, ["x"]),
        (61, ["x"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p", _NO_POWER, (
        (28, ["x"]),
    )),
    ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p", _NO_POWER, (
        (25, ["x"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q", _NO_POWER, (
        (68, ["Add[v0, Multiply[v1, x]]"]),
        (53, ["x"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p", _NO_POWER, (
        (15, ["Add[v0, Multiply[v1, x]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p", _NO_POWER, (
        (21, ["Add[v0, Multiply[v1, x]]"]),
    )),
    ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p", _NO_POWER, (
        (21, ["Add[v0, Multiply[v1, x]]"]),
    )),
    ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p", _NO_POWER, (
        (30, ["Add[v0, Multiply[v1, x]]"]),
        (20, ["x"]),
    )),
    ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p", _NO_POWER, (
        (88, ["Add[v0, Multiply[v1, x]]"]),
        (73, ["x"]),
        (74, ["x"]),
    )),
    ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p", _NO_POWER, (
        (20, ["Add[v0, Multiply[v1, x]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r", _NO_POWER, (
        (20, ["x"]),
    )),
    ("rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions", _NO_POWER, (
        (16, ["Multiply[c, Power[x, -1]]"]),
        (19, ["Multiply[d, Power[x, -1]]"]),
        (22, ["Multiply[d, Power[x, -1]]"]),
    )),
    ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q", _NO_POWER, (
        (83, ["Power[x, 2]"]),
    )),
    ) for n, cuts in rules}
