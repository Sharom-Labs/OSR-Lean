"""Cuts of inverse hyperbolic results and special functions."""

from __future__ import annotations

from .config import RELEASE
from .cut_terms import (_ABX, _ARCTAN_CUT, _ARCTAN_LN_CUT, _ARCTAN_RESULT, _CXN, _JUMPS_ARCTAN,
                        _JUMPS_ARCTAN_U, _JUMPS_RATIO, _JUMPS_SEGMENT, _JUMPS_U, _LN_CUT,
                        _LN_JUMPS, _LN_X, _LN_X_ONLY, _LN_X_ZERO, _NO_POWER, _NO_VALUE,
                        _ONE_LOG_JUMPS, _QUADRATIC_RATIO, _RATIO_SEGMENT, _REAL_SEGMENT,
                        _ROOT_SEGMENT, _SEVEN_LOGS, _SEVEN_LOGS_WHY, _SHIFTED, _SHIFTED_JUMP,
                        _SHIFTED_POWER, _SHIFTED_WHY, _SHIFT_JUMPS, _W1, _W2, _W_EI, _W_GAMMA,
                        _W_LN, _W_NO_VALUE, _3_3, _7_3)

INVERSE_HYPERBOLIC_CUTS = {
    **{"rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/"
       f"7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:{n}": (
           [], ["Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]"],
           "Sqrt[1 - c^2 x^2], Hypergeometric2F1, and HypergeometricPFQ in the result have branch cuts where "
           "c^2 x^2 is a real number of at least 1, and the integrand has a value there.") for n in (34, 35)},
    **{f"{source}/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n{n}": (
           [], ["Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]"],
           "Sqrt[1 - c^2 x^2] in the result has a branch cut where c^2 x^2 is a real number of at least 1, and "
           "the integrand has a value there.")
       for source, numbers in ((f"rubi@{RELEASE}:7 Inverse hyperbolic functions", (".m:5", ".m:8", ".m:27")),
                               ("rubi:7 Inverse hyperbolic functions", (":23", ":24", ":29"))) for n in numbers},
    **{f"rubi@{RELEASE}:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/"
       f"7.3.6 Exponentials of inverse hyperbolic tangent.m:{n}": (
           [], ["x"],
           "the result and the new integral have powers of 1/x, which have no value where x is a negative real number, unless "
           "the exponent is an integer, although the integrand can have one there.", _NO_POWER) for n in (52, 53, 57, 59, 60)},
    **{f"rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/{n}": ([], ["x"], _LN_X) for n in (
        "7.3.4 Miscellaneous inverse hyperbolic tangent:15", "7.3.4 Miscellaneous inverse hyperbolic tangent:16",
        "7.3.7 Miscellaneous inverse hyperbolic tangent:15")},
    "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:19": (
        [], ["Atanh[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]]"], _LN_CUT),
    "rubi:3 Logarithms/3.5 Miscellaneous logarithms:7":
        ([], [f"Add[1, Multiply[e, Power[Power[F, Multiply[c, {_ABX}]], n]]]"], _LN_CUT),
    "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/"
    "1.1.2.3 (a+b x^2)^p (c+d x^2)^q:25": (
        [], ["Multiply[Add[c, Multiply[d, Power[x, 2]]], Power[c, -1]]"],
        "EllipticF[ArcSin[w], 1/2] has a branch cut where 1 - w^2/2 = c/(c + d x^2) is a negative real "
        "number, and the integrand has a value there."),
    "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:19": (
        [], ["Add[1, Exp[Multiply[2, Add[d, Multiply[e, x]]]]]"],
        "Hypergeometric2F1 has a branch cut where 1 - z is a negative real number or 0, for its last "
        "argument z, and the integrand has a value where 1 - z < 0. For n <= 0 the function is a polynomial "
        "in z, and the exclusion is not necessary."),
    "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/"
    "1.1.2.3 (a+b x^2)^p (c+d x^2)^q:31": (
        [], [_QUADRATIC_RATIO],
        "Hypergeometric2F1 has a branch cut where 1 - z is a negative real number or 0, for its last "
        "argument z, and the integrand has a value there."),
    "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/"
    "1.1.3.3 (a+b x^n)^p (c+d x^n)^q:40": (
        [], [_QUADRATIC_RATIO, "Add[1, Multiply[d, Power[c, -1], Power[x, 2]]]"],
        "the last square root and the arctangent in the result have branch cuts there, and the "
        "integrand has a value."),
    "rubi@" + RELEASE + ":7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/"
    "7.3.6 Exponentials of inverse hyperbolic tangent.m:82": (
        [], [f"Add[1, Multiply[c, {_ABX}]]", f"Add[1, Multiply[-1, Multiply[c, {_ABX}]]]"],
        "the new integral has arctanh(c (a + b x)), which has no value on its branch cuts, although "
        "the integrand can have one.", _NO_VALUE),
    **{f"rubi:8 Special functions/{s}:{n}": ([], [_CXN], _LN_CUT) for s, ns in (
        ("8.1 Error functions", (49, 50, 51, 53, 54, 55)),
        ("8.2 Fresnel integral functions", (51, 52, 54, 55)),
        ("8.3 Exponential integral functions", (20,)),
        ("8.4 Trig integral functions", (25, 26, 28, 29)),
        ("8.5 Hyperbolic integral functions", (25, 26, 28, 29)),
        ("8.6 Gamma functions", (18,))) for n in ns},
    **{"rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/"
       f"7.3.1 u (a+b arctanh(c x^n))^p:{n}": (["x"], ["x"], _LN_X, _LN_X_ZERO) for n in (3, 4)},
    **{"rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/"
       f"7.3.1 u (a+b arctanh(c x^n))^p:{n}": ([], ["u"], _LN_CUT, _JUMPS_U) for n in range(137, 141)},
    **{f"rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:{n}": (
        [], ["Add[1, Power[Multiply[c, x], 2]]", _W2] if n % 2 else
        ["Add[1, Power[Power[Multiply[c, x], -1], 2]]", _W1, _W2], _ARCTAN_RESULT) for n in range(5, 9)},
    **{f"rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:{n}": (
        [], ["Add[1, Power[Power[Multiply[c, x], -1], 2]]"], _ARCTAN_CUT, _JUMPS_RATIO) for n in (18, 84)},
    "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:83": (
        [], ["Add[1, Power[Multiply[c, x], 2]]", "Add[1, Multiply[ImaginaryI, Power[Multiply[c, x], -1]]]"],
        _RATIO_SEGMENT, _JUMPS_SEGMENT + _ROOT_SEGMENT),
    "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:103": (
        ["Multiply[c, x]"], ["Add[1, Power[Multiply[c, x], -1]]"], _RATIO_SEGMENT,
        _JUMPS_SEGMENT + _REAL_SEGMENT),
    **{f"rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:{n}": (
        [], [f"Add[1, Power[{'Multiply[c, x]' if n % 2 else 'Power[Multiply[c, x], -1]'}, 2]]"]
        + (["u"] if n < 121 else []),
        *((_ARCTAN_LN_CUT, _JUMPS_ARCTAN_U) if n < 121 else (_ARCTAN_CUT, _JUMPS_ARCTAN)))
       for n in range(117, 125)},
    **{f"rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:{n}": (
        [], ["Multiply[Add[a, Multiply[b, Asinh[Add[c, Multiply[d, Power[x, 2]]]]]], Power[Multiply[2, b], -1]]"],
        "the result contains the hyperbolic cosine integral of (a + b arcsinh(c + d x^2))/(2 b), which is not continuous over C "
        "on the negative real axis, although the integrand has a value there.") for n in (7, 10)},
    **{f"rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/{f}:{n}": (
        [], [f"Multiply[{k}c, x]"], f"the result contains {g}(1 - 2/(1 - c x)), whose derivative is 1/(2 x). It has no value where "
        f"{t} is a negative real number or 0, although the integrand has a value there.")
       for f, n, k, g, t in (("7.3.1 u (a+b arctanh(c x^n))^p", 5, "-1, ", "arctanh", "-c x"),
                             ("7.3.2 (d x)^m (a+b arctanh(c x^n))^p", 3, "-1, ", "arctanh", "-c x"),
                             ("7.3.1 u (a+b arctanh(c x^n))^p", 6, "", "arccoth", "c x"),
                             ("7.3.2 (d x)^m (a+b arctanh(c x^n))^p", 4, "", "arccoth", "c x"))},
    "rubi:8 Special functions/8.1 Error functions:11": (["x"], ["x"], _LN_X),
    **{f"rubi:8 Special functions/{s}:{n}": ([], ["x"], _LN_X_ONLY) for s, ns in (
        ("8.3 Exponential integral functions", (3, 5)), ("8.4 Trig integral functions", (4,)),
        ("8.5 Hyperbolic integral functions", (4,)), ("8.6 Gamma functions", (2, 5))) for n in ns},
    **{f"rubi:8 Special functions/8.8 Polylogarithm function:{n}":
       ([], ["Multiply[f, Power[Add[d, Multiply[e, x]], n]]"], _LN_CUT) for n in (15, 18, 23, 24)},
    **{f"rubi:9 Miscellaneous/9.2 Piecewise linear functions:{n}": ([], [_ABX], _LN_CUT) for n in (18, 19)},
    **{f"rubi:9 Miscellaneous/9.2 Piecewise linear functions:{n}": ([], [
        "Multiply[D[v, x], u, Power[Add[Multiply[D[v, x], u], Multiply[-1, D[u, x], v]], -1]]"],
        "Hypergeometric2F1[..., z] with 1 - z = b u/(b u - a v) in the result, for a = u' and b = v', is not continuous "
        "where this is a negative real number.", why) for n, why in (
            (8, " The integrand can be continuous there."),
            (17, " The power (b u/(b u - a v))^m in the result has no value there."))},
    **{f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:{n}": (
        [_SHIFTED], [_SHIFTED], _SHIFTED_WHY, _SHIFTED_JUMP.format(p=p)) for n, p in ((13, 2), (15, 3))},
    **{f"rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.12 (d+e x)^m tanh(a+b x+c x^2)^n:{n}": (
        [], [f"{f}[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]"],
        f"the logarithm of {f}[a + b x + c x^2] in the result has a value where its argument is a negative real number, but "
        "it is not continuous there, and the integrand has a value there.", _ONE_LOG_JUMPS)
       for f, n in (("Cosh", 3), ("Sinh", 4))},
    "rubi:8 Special functions/8.3 Exponential integral functions:22": (
        [], [_CXN, "Multiply[e, x]"], _SHIFTED_POWER, _SHIFT_JUMPS),
    "rubi:8 Special functions/8.6 Gamma functions:20": (
        [], [_CXN, "Multiply[e, x]"], _SHIFTED_POWER, _SHIFT_JUMPS),
    f"rubi:{_3_3}:41": ([], _SEVEN_LOGS, "the logarithms in the result have values where their arguments are negative real "
                        "numbers, but they are not continuous there, and the integrand has a value there.", _SEVEN_LOGS_WHY),
    "rubi:8 Special functions/8.9 Product logarithm function:30": (
        ["ProductLog[Multiply[a, x]]"], ["ProductLog[Multiply[a, x]]"],
        "the result contains the logarithm of ProductLog[a x], which has no value over R where "
        "a x < 0 and is not continuous over C where ProductLog[a x] is a negative real number, "
        "although the integrand has a value there."),
    **{f"rubi:8 Special functions/8.9 Product logarithm function:{n}": ([], [e], why, _LN_JUMPS if n == 33 else _W_NO_VALUE) for n, e, why in (
        (14, "ProductLog[Add[a, Multiply[b, x]]]", _W_EI.format("W", "ProductLog[a + b x]")),
        (18, "Multiply[-1, ProductLog[Add[a, Multiply[b, x]]]]", _W_GAMMA.format("-ProductLog[a + b x]")),
        (23, "Multiply[-1, p, ProductLog[Multiply[a, Power[x, n]]]]", _W_EI.format("-p W", "ProductLog[a x^n]")),
        (32, "Multiply[-1, Add[m, 1], ProductLog[Multiply[a, x]]]", _W_GAMMA.format("-(m + 1) ProductLog[a x]")),
        (33, "ProductLog[Multiply[a, Power[x, n]]]", _W_LN),
        (37, "Multiply[-1, p, ProductLog[Multiply[a, Power[x, n]]]]", _W_EI.format("-p W", "ProductLog[a x^n]")),
        (42, "Multiply[-1, Add[m, 1], ProductLog[Multiply[a, x]]]", _W_GAMMA.format("-(m + 1) ProductLog[a x]")))},
    **{f"rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:{n}": (
        [], ["x"], "the result contains (e x)^m and (1/x)^m. Over C the second has no value where x is a negative real "
        "number and m is not an integer, although the integrand can have one there.", _W_NO_VALUE) for n in (47, 48)},
    "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:18": (
        [], ["Multiply[d, Power[x, n]]"], "the result contains CoshIntegral[d x^n], which over C is not continuous where "
        "d x^n is a negative real number, although the integrand has a value there.", _LN_JUMPS),
    **{f"rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:{n}": (
        [], [f"Add[-1, {t}]", "x"], "the integral that remains has the power p of the first listed expression, which has no value "
        "where that expression is a negative real number, unless p is an integer, and both integrands have powers of x or "
        "ln(x), whose cut is the second one.", _NO_POWER) for n, t in (
            *((n, "Multiply[Power[E, Multiply[2, a, d]], Power[x, Multiply[2, b, d]]]") for n in (27, 31)),
            *((n, "Multiply[-1, Power[E, Multiply[2, a, d]], Power[x, Multiply[2, b, d]]]") for n in (28, 32)))},
    **{f"rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:{n}": (
        [], ["Multiply[c, Power[x, n]]", "x"], "the result and the integrals that remain contain powers of c x^n and of x, "
        "which have no value where the base is a negative real number, unless the exponent is an integer, although the "
        "integrand can have a value there.", _NO_POWER) for n in (25, 26)},
    "rubi:8 Special functions/8.3 Exponential integral functions:11": (
        [], ["x", "Multiply[-1, b, x]"],
        "the result contains ln(x), which is not continuous over C on the negative real axis, and ExpIntegralE[1, -b x], "
        "which has no value where -b x is a negative real number, although the integrand has a value there.",
        " On the first cut the result jumps by a constant that is not 0 (ln(x) jumps by 2 pi i, and its factor "
        "ExpIntegralEi[b x] + ExpIntegralE[1, -b x] is pi i or -pi i), and on the second the integral that remains has no "
        "value, so both exclusions are necessary."),
    "rubi:8 Special functions/8.8 Polylogarithm function:12": (
        [], ["Add[d, Multiply[e, x]]"],
        "the result contains ln(d + e x), which is not continuous over C where d + e x is a negative real number, "
        "although the integrand has a value there.",
        " The logarithm jumps by 2 pi i there, and no other term of the result makes up for it, so the exclusion "
        "is necessary."),
}
