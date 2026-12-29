"""Cuts introduced by extracting a locally constant factor from a power."""

from __future__ import annotations

from .cut_terms import _NO_POWER, _TAKEN_OUT

SINGLE_POWER_CUTS = {
    # A constant taken out of a power: (path, ((rule, base of the power in the new integral), ...))
    **{f"{path}:{n}": ([], [cut], _TAKEN_OUT, _NO_POWER) for path, cuts in (
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n", (
            (28, "Add[1, Multiply[Multiply[d, x], Power[c, -1]]]"),
            (29, "Multiply[Multiply[Multiply[-1, d], x], Power[c, -1]]"),
            (32, "Multiply[Multiply[b, Add[c, Multiply[d, x]]], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]"),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m", (
            (50, "Multiply[Multiply[b, Add[c, Multiply[d, x]]], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]"),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m", (
            (75, "Add[1, Multiply[Multiply[d, x], Power[c, -1]]]"),
            (77, "Multiply[Multiply[b, Add[c, Multiply[d, x]]], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]"),
            (79, "Multiply[Multiply[b, Add[e, Multiply[f, x]]], Power[Add[Multiply[b, e], Multiply[Multiply[-1, a], f]], -1]]"),
            (80, "Multiply[Multiply[b, Add[c, Multiply[d, x]]], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p", (
            (63, "Add[1, Multiply[Multiply[d, x], Power[c, -1]]]"),
            (65, "Multiply[Multiply[b, Add[c, Multiply[d, x]]], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]"),
            (67, "Multiply[Multiply[b, Add[e, Multiply[f, x]]], Power[Add[Multiply[b, e], Multiply[Multiply[-1, a], f]], -1]]"),
            (68, "Multiply[Multiply[b, Add[c, Multiply[d, x]]], Power[Add[Multiply[b, c], Multiply[Multiply[-1, a], d]], -1]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p", (
            (33, "Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p", (
            (32, "x"),
            (35, "x"),
            (39, "x"),
            (41, "Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q", (
            (70, "Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q", (
            (32, "x"),
            (85, "Add[1, Multiply[Multiply[b, Power[x, 2]], Power[a, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p", (
            (33, "Add[1, Multiply[Multiply[d, x], Power[c, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p", (
            (43, "Add[1, Multiply[Multiply[b, Power[x, n]], Power[a, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p", (
            (70, "x"),
            (71, "x"),
            (74, "x"),
            (75, "x"),
            (79, "x"),
            (81, "Add[1, Multiply[Multiply[b, Power[x, n]], Power[a, -1]]]"),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m", (
            (98, "x"),
            (99, "x"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q", (
            (52, "Add[1, Multiply[Multiply[b, Power[x, n]], Power[a, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q", (
            (3, "x"),
            (66, "Add[1, Multiply[Multiply[b, Power[x, n]], Power[a, -1]]]"),
            (71, "x"),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m", (
            (81, "x"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r", (
            (3, "x"),
            (23, "x"),
            (32, "x"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.2 (c x)^m (a x^j+b x^n)^p", (
            (5, "x"),
            (15, "x"),
            (19, "x"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q", (
            (8, "x"),
        )),
        ("rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m", (
            (43, "Add[1, Multiply[Multiply[e, x], Power[d, -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p", (
            (52, "Add[1, Multiply[Multiply[e, x], Power[d, -1]]]"),
            (53, "Add[1, Multiply[Multiply[e, x], Power[d, -1]]]"),
            (90, "x"),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p", (
            (28, "x"),
        )),
        ("rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p", (
            (5, "x"),
            (6, "x"),
            (99, "x"),
            (102, "x"),
        )),
        ("rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p", (
            (6, "x"),
            (14, "Add[1, Multiply[Multiply[e, Power[d, -1]], Power[x, 2]]]"),
        )),
        ("rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent", (
            (18, "Add[1, Multiply[Power[a, 2], Power[x, 2]]]"),
            (27, "Add[1, Multiply[Power[a, 2], Power[x, 2]]]"),
            (30, "Add[1, Multiply[Power[a, 2], Power[x, 2]]]"),
        )),
        ("rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p", (
            (15, "x"),
            (16, "x"),
        )),
        ("rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p", (
            (13, "x"),
            (14, "x"),
        )),
        ("rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p", (
            (17, "x"),
            (18, "x"),
        )),
        ("rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent", (
            (21, "Add[1, Multiply[Multiply[-1, Power[a, 2]], Power[x, 2]]]"),
            (31, "Add[1, Multiply[Multiply[-1, Power[a, 2]], Power[x, 2]]]"),
            (34, "Add[1, Multiply[Multiply[-1, Power[a, 2]], Power[x, 2]]]"),
            (60, "Add[1, Multiply[d, Power[Multiply[c, x], -1]]]"),
            (75, "Add[1, Multiply[Multiply[-1, 1], Power[Multiply[Power[a, 2], Power[x, 2]], -1]]]"),
        )),
        ("rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p", (
            (173, "x"),
        )),
        ("rubi:2 Exponentials/2.3 Miscellaneous exponentials", (
            (20, "Add[c, Multiply[d, x]]"),
        )),
        ("rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n", (
            (27, "Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"),
            (28, "Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"),
            (31, "Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"),
            (32, "Add[1, Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]]"),
        )),
        ("rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n", (
            (14, "Add[1, Multiply[Power[c, 2], Power[x, 2]]]"),
            (16, "Add[1, Multiply[Power[c, 2], Power[x, 2]]]"),
        )),
    ) for n, cut in cuts},
}
