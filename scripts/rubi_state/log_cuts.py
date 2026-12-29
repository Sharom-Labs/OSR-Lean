"""Cuts of moving logarithms and of exponential and logarithmic results."""

from __future__ import annotations

from .config import RELEASE
from .cut_terms import (_ABX, _CDEX, _CDX, _CXN, _C_RATIO_POWER, _C_SPLIT_POWERS, _FGX, _GHX,
                        _INNER_JUMPS, _INTEGRAND_JUMPS, _LN_ARCTAN_BODY, _LN_BINOMIAL, _LN_BODY,
                        _LN_CUT, _LN_LINEAR, _LN_LINEAR_2, _LN_LINEAR_3, _LN_PRODUCT, _LN_RATIO,
                        _LN_ROOT, _LN_SQUARE, _LN_TWO_POWERS, _LN_X_CUT, _LOG_ARGUMENT, _NO_POWER,
                        _SQUARE, _SQUARE_INVERSE, _TWO_FACTORS, _W_2F1, _W_EXPEI, _W_GAMMA,
                        _W_LINEAR, _W_LINEAR_NEG, _W_LN_PARTS, _W_LN_PARTS_X, _W_NESTED_NEG,
                        _W_POWER, _W_POWER_NEG, _W_RATIO_POWER, _W_ROOT_FACTOR, _W_SPLIT_LOG,
                        _W_SPLIT_POWERS, _W_SQUARE, _Y_ABX, _Y_CDX, _Y_FGX, _3_1, _3_2_1, _3_2_2,
                        _3_2_3, _3_3, _3_4, _3_5, _534, _7_3)

_LN_BODIES = [
    (["Add[f, Multiply[g, Power[x, 2]]]"], [
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:156",
        f"rubi:{_7_3}7.3.4 u (a+b arctanh(c x))^p:136"]),
    (["Add[f, Multiply[g, Power[x, 2]]]", "Multiply[Multiply[-1, Power[c, 2]], Power[x, 2]]"], [
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:157",
        f"rubi:{_7_3}7.3.4 u (a+b arctanh(c x))^p:137"]),
    ([_CXN], ["rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:3",
              *(f"rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:{n}" for n in (1, 3, 4, 5, 6)),
              *(f"rubi:{_3_1}:{n}" for n in (2, 5, 10, 11, 12, 13, 22)), f"rubi@{RELEASE}:{_3_1}.m:7",
              *(f"rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:{n}" for n in (3, 6, 8, 9)),
              *(f"rubi:3 Logarithms/3.5 Miscellaneous logarithms:{n}" for n in (16, 21, 23)),
              f"rubi@{RELEASE}:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:8",
              *(f"rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:{n}" for n in (1, 5, 6, 7, 9, 10))]),
    ([_CXN, "Multiply[f, Power[x, r]]"], ["rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:28"]),
    (["Multiply[d, Power[Add[e, Multiply[f, Power[x, m]]], r]]", _CXN],
     ["rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:33"]),
    ([_LN_LINEAR], [*(f"rubi:{_3_3}:{n}" for n in (7, 10, 12, 22, 34, 39)), f"rubi@{RELEASE}:{_3_3}.m:44"]),
    (["Multiply[f, Power[x, m]]", _LN_LINEAR], [*(f"rubi:{_3_3}:{n}" for n in (27, 31)), f"rubi@{RELEASE}:{_3_3}.m:34"]),
    ([_LN_LINEAR, "Multiply[f, Power[x, m]]"], [f"rubi:{_3_3}:{n}" for n in (29, 30)]),
    (["Multiply[c, Power[Add[d, Multiply[e, Power[x, -1]]], p]]"], [f"rubi:{_3_4}:2"]),
    ([_LN_LINEAR, _LN_LINEAR_2], [f"rubi:{_3_3}:35", *(f"rubi@{RELEASE}:{_3_3}.m:{n}" for n in (45, 55))]),
    ([_LN_BINOMIAL], [*(f"rubi:{_3_4}:{n}" for n in (1, 3, 7, 9, 14)),
                      *(f"rubi@{RELEASE}:{_3_4}.m:{n}" for n in (2, 4, 12))]),
    ([_LN_BINOMIAL, "Multiply[f, Power[x, q]]"], [f"rubi:{_3_4}:27"]),
    ([_LN_RATIO], [f"rubi:{_3_2_1}:{n}" for n in (1, 13)]),
    (["Multiply[e, Power[Add[a, Multiply[b, x]], n], Power[Add[c, Multiply[d, x]], mn]]"],
     [f"rubi:{_3_2_1}:{n}" for n in (2, 14)]),
    ([_LN_PRODUCT], [f"rubi:{_3_2_3}:{n}" for n in (2, 4, 7)]),
    ([_LN_PRODUCT, "Multiply[i, Power[Add[g, Multiply[h, x]], n]]"], [f"rubi:{_3_2_3}:8"]),
    ([_LN_PRODUCT, "Multiply[i, Power[Multiply[j, Power[Add[g, Multiply[h, x]], t]], u]]"], [f"rubi:{_3_2_3}:18"]),
    (["Multiply[c, Power[Log[Multiply[d, Power[x, n]]], p]]", "Multiply[d, Power[x, n]]"],
     [*(f"rubi:3 Logarithms/3.5 Miscellaneous logarithms:{n}" for n in (1, 3)),
      f"rubi@{RELEASE}:3 Logarithms/3.5 Miscellaneous logarithms.m:3"]),
    ([f"Add[a, Multiply[b, Power[Power[F, Multiply[e, {_CDX}]], n]]]"],
     [f"rubi@{RELEASE}:2 Exponentials/2.3 Miscellaneous exponentials.m:95"]),
    (["Multiply[d, x]"], [f"rubi:2 Exponentials/2.3 Miscellaneous exponentials:{n}" for n in (6, 7)]
     + [f"rubi@{RELEASE}:2 Exponentials/2.3 Miscellaneous exponentials.m:{n}" for n in (7, 8)]),
    ([_LN_LINEAR], [f"rubi:2 Exponentials/2.3 Miscellaneous exponentials:{n}" for n in (69, 70, 73, 75)]),
    (["Multiply[b, x]"], [f"rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:{n}"
                          for n in (47, 48, 49, 50)]),
    ([_CXN], [f"rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:{n}"
              for n in (1, 2, 5, 6, 11, 12, 13, 14, 15, 16, 21, 22, 29, 30, 33, 34, 39, 40, 45, 46)]),
    (["x"], [f"rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:{n}"
             for n in (7, 8, 17, 18, 35, 36, 41, 42)]),
    ([_LN_LINEAR_3], [
        *(f"rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:{n}" for n in (29, 30)),
        f"rubi@{RELEASE}:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:41",
        "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:15",
        f"rubi@{RELEASE}:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m:21",
        "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n:17"]),
    (["Add[f, Multiply[g, x]]"], [
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:136",
        f"rubi:{_7_3}7.3.4 u (a+b arctanh(c x))^p:116"]),
    (["Add[f, Multiply[g, Power[x, 2]]]"], [
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:154",
        f"rubi:{_7_3}7.3.4 u (a+b arctanh(c x))^p:134",
        f"rubi@{RELEASE}:{_7_3}7.3.4 u (a+b arctanh(c x))^p.m:147",
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:162",
        f"rubi:{_7_3}7.3.4 u (a+b arctanh(c x))^p:142",
        f"rubi@{RELEASE}:{_7_3}7.3.4 u (a+b arctanh(c x))^p.m:155",
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:164",
        f"rubi:{_7_3}7.3.4 u (a+b arctanh(c x))^p:144",
        f"rubi@{RELEASE}:{_7_3}7.3.4 u (a+b arctanh(c x))^p.m:161"]),
    (["Add[f, Multiply[g, x]]"], [f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:135",
                                  f"rubi:{_7_3}7.3.4 u (a+b arctanh(c x))^p:115",
                                  f"rubi@{RELEASE}:{_7_3}7.3.4 u (a+b arctanh(c x))^p.m:127"]),
    ([_CXN], [
        *(f"rubi@{RELEASE}:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m:{n}" for n in (19,)),
        *(f"rubi@{RELEASE}:{_3_1}.m:{n}" for n in (3, 16, 24, 26)),
        *(f"rubi@{RELEASE}:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:{n}" for n in (3, 59, 60)),
        *(f"rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:{n}" for n in (17, 18, 19, 20)),
        *(f"rubi:{_3_1}:{n}" for n in (3, 23, 24, 25, 26, 27)),
        *(f"rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:{n}" for n in (42, 43, 58, 59)),
    ]),
    ([_CXN, "Multiply[f, Power[x, r]]"], [
        *(f"rubi@{RELEASE}:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:{n}" for n in (33, 38)),
        *(f"rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:{n}" for n in (50, 51)),
    ]),
    (["Multiply[d, Power[Add[e, Multiply[f, Power[x, m]]], r]]", _CXN], [
        *(f"rubi@{RELEASE}:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:{n}" for n in (42, 43, 48, 50)),
        *(f"rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:{n}" for n in (53, 54, 55, 57)),
    ]),
    (["Multiply[d, Add[e, Multiply[f, Power[x, m]]]]", _CXN], [
        *(f"rubi@{RELEASE}:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:{n}" for n in (49,)),
        *(f"rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:{n}" for n in (56,)),
    ]),
    ([_LN_LINEAR], [
        *(f"rubi@{RELEASE}:{_3_3}.m:{n}" for n in (26, 59)),
        *(f"rubi:{_3_3}:{n}" for n in (52, 55, 61)),
        "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:1",
    ]),
    ([_LN_RATIO], ["rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:1"]),
    (["Multiply[f, Power[x, m]]", _LN_LINEAR], [
        *(f"rubi@{RELEASE}:{_3_3}.m:{n}" for n in (35, 40)),
        *(f"rubi:{_3_3}:{n}" for n in (59, 60)),
    ]),
    ([_LN_BINOMIAL], [
        *(f"rubi@{RELEASE}:{_3_4}.m:{n}" for n in (38,)),
        *(f"rubi:{_3_4}:{n}" for n in (34, 39)),
    ]),
    ([_LN_SQUARE], [
        *(f"rubi@{RELEASE}:{_7_3}7.3.4 u (a+b arctanh(c x))^p.m:{n}" for n in (158, 159)),
        *(f"rubi:{_7_3}7.3.4 u (a+b arctanh(c x))^p:{n}" for n in (160, 161)),
    ]),
]


_LN_ARCTAN_BODIES = [
    ([_LN_SQUARE, _SQUARE], [f"rubi:{_534}:144"]),
    ([_LN_SQUARE, _SQUARE], [
        *(f"rubi@{RELEASE}:{_534}.m:{n}" for n in (156, 158)),
        *(f"rubi:{_534}:{n}" for n in (158, 160)),
    ]),
    ([_LN_SQUARE, _SQUARE_INVERSE], [
        *(f"rubi@{RELEASE}:{_534}.m:{n}" for n in (157, 159)),
        *(f"rubi:{_534}:{n}" for n in (159, 161)),
    ]),
    ([_LN_SQUARE, _SQUARE], [f"rubi:{_534}:{n}" for n in (134, 136, 142)]),
    ([_LN_SQUARE, _SQUARE_INVERSE], [f"rubi@{RELEASE}:{_534}.m:{n}" for n in (147, 155, 161)]),
    (["Add[f, Multiply[g, x]]", _SQUARE], [f"rubi@{RELEASE}:{_534}.m:127", f"rubi:{_534}:115"]),
    (["Add[f, Multiply[g, x]]", _SQUARE_INVERSE], [f"rubi:{_534}:116"]),
]


_LOG_RESULT_CUTS = [
    (["Add[a, Multiply[b, Atanh[Power[Multiply[c, x], -1]]]]", "Add[a, Multiply[b, Atanh[Multiply[c, x]]]]"], [
        f"rubi@{RELEASE}:{_7_3}7.3.4 u (a+b arctanh(c x))^p.m:137"]),
    (["Multiply[2, Power[Add[1, Multiply[Multiply[e, x], Power[d, -1]]], -1]]"], [
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:10",
        f"rubi:{_7_3}7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:2"]),
    (["Add[2, Multiply[Multiply[-1, 2], Power[Add[1, Multiply[Multiply[e, x], Power[d, -1]]], -1]]]"], [
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:23",
        f"rubi:{_7_3}7.3.4 u (a+b arctanh(c x))^p:3",
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:24"]),
    (["Multiply[Multiply[Multiply[2, c], Add[d, Multiply[e, x]]], Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]"], [
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:11",
        f"rubi:{_7_3}7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:3"]),
    (["Multiply[2, Power[Add[1, Multiply[c, x]], -1]]", "Multiply[Multiply[Multiply[2, c], Add[d, Multiply[e, x]]], Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]"], [
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:12",
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:14",
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:16",
        f"rubi:{_7_3}7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:4"]),
    (["Add[d, Multiply[e, x]]"], [
        f"rubi@{RELEASE}:{_7_3}7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p.m:13",
        f"rubi:{_7_3}7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:13",
        f"rubi@{RELEASE}:{_7_3}7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p.m:14",
        f"rubi:{_7_3}7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p:14"]),
    (["Multiply[k[a, b, c], Add[a, Multiply[b, Atanh[Multiply[c, x]]]]]"], [
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:33"]),
    (["Multiply[k[a, b, c], Add[a, Multiply[b, Atanh[Power[Multiply[c, x], -1]]]]]"], [
        f"rubi:{_7_3}7.3.1 u (a+b arctanh(c x^n))^p:34"]),
    (["Qn[x]"], [
        "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:17"]),
    (["Qn[x]"], [
        "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:19"]),
    (["Add[Add[a, Multiply[b, x]], Multiply[c, Power[x, 2]]]"], [
        "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:15"]),
]


LOG_CUTS = {
    **{rule: ([], cuts, _LN_BODY, _INTEGRAND_JUMPS) for cuts, rules in _LN_BODIES for rule in rules},
    **{rule: ([], cuts, _LN_ARCTAN_BODY, _INTEGRAND_JUMPS) for cuts, rules in _LN_ARCTAN_BODIES for rule in rules},
    f"rubi:{_534}:137": (
        [], [_LN_SQUARE, "Multiply[Power[c, 2], Power[x, 2]]", _SQUARE_INVERSE],
        "ln(z) has a value where z is a negative real number, and arctan(z) where 1 + z^2 is one, but they are not continuous "
        "there. The integrand contains ln(f + g x^2) and arctan(1/(c x)), and the second new integral ln(c^2 x^2).",
        " On the first and the last cut the integrand itself jumps, and on the second one the second new integrand does "
        "(checked numerically at 12 random points of each cut, not proved in Lean). Over ℂ, a function that is not continuous "
        "at a point has no antiderivative near it (proved in Lean: no_antiderivative_of_not_continuousAt in "
        "OSR/Toolkit/JumpNoAntiderivative.lean), so the exclusion is necessary for general parameters."),
    **{f"{r}:2 Exponentials/2.2 (c+d x)^m (F^(g (e+f x)))^n (a+b (F^(g (e+f x)))^n)^p{m}:1":
       (*[["Add[1, Multiply[Multiply[b, Power[Power[F, Multiply[g, Add[e, Multiply[f, x]]]], n]], Power[a, -1]]]"]] * 2,
        "the result contains the logarithm of 1 + b (F^(g (e + f x)))^n/a, which has no value over R and is not continuous "
        "over C where that is a negative real number, although the integrand has a value there.")
       for r, m in (("rubi", ""), (f"rubi@{RELEASE}", ".m"))},
    **{f"rubi:2 Exponentials/2.3 Miscellaneous exponentials:{n}": ([], [_LN_LINEAR, "Add[d, Multiply[e, x]]"],
        "the integrand contains a logarithm and the result a power of d + e x, which are not continuous over C where the "
        "argument or the base is a negative real number.") for n in (74, 76)},
    **{r: ([], ["Add[d, Multiply[e, x]]"],
        "the result contains the power k m of d + e x, which has no value over C where d + e x is a negative real number, "
        "unless the exponent is an integer, although the integrand can have a value there.", _NO_POWER) for r in (
            "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:14",
            "rubi:2 Exponentials/2.3 Miscellaneous exponentials:107")},
    **{f"{r}:2 Exponentials/{sec}:{n}": ([], [cut], why.format(z)) for r, sec, n, cut, why, z in (
        ("rubi", "2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p", 3, _W_LINEAR, _W_EXPEI, "f g (c + d x) ln(F)/d"),
        ("rubi", "2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p", 6, _W_LINEAR_NEG, _W_GAMMA, "-f g (c + d x) ln(F)/d"),
        ("rubi", "2.3 Miscellaneous exponentials", 12, _W_POWER_NEG, _W_GAMMA, "-b (c + d x)^n ln(F)"),
        ("rubi", "2.3 Miscellaneous exponentials", 14, _W_POWER, _W_EXPEI, "b (c + d x)^n ln(F)"),
        ("rubi", "2.3 Miscellaneous exponentials", 21, _W_POWER_NEG, _W_GAMMA, "-b (c + d x)^n ln(F)"),
        ("rubi", "2.3 Miscellaneous exponentials", 41, _W_SQUARE, _W_EXPEI, "(b + 2 c x)^2 ln(F)/(4 c)"),
        (f"rubi@{RELEASE}", "2.3 Miscellaneous exponentials.m", 99, _W_NESTED_NEG, _W_GAMMA,
         "-d (c (a + b x)^n)^m ln(F)"))},
    **{f"rubi:2 Exponentials/2.3 Miscellaneous exponentials:{n}":
       ([], ["Add[1, Multiply[b, Power[a, -1], Power[F, Multiply[e, Add[c, Multiply[d, x]]]]]]"], why) for n, why in (
        (56, _W_2F1), (57, _W_2F1 + " The power of (a + b F^(e (c + d x)))/a in the result has its cut there, too."))},
    "rubi:2 Exponentials/2.3 Miscellaneous exponentials:52":
       ([], ["Add[1, Multiply[b, Power[a, -1], Power[F, Multiply[e, Add[c, Multiply[d, x]]]]]]"],
        "the result contains a power of 1 + b F^(e (c + d x))/a, which is not continuous over C where that is a negative "
        "real number, although the integrand is."),
    **{f"rubi:3 Logarithms/{r}": ([], [_CXN], _LN_CUT) for r in (
        "3.1.1 (a+b log(c x^n))^p:5", "3.1.1 (a+b log(c x^n))^p:6", "3.1.2 (d x)^m (a+b log(c x^n))^p:2",
        "3.1.2 (d x)^m (a+b log(c x^n))^p:10", "3.1.5 u (a+b log(c x^n))^p:27",
        "3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:11", "3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:12")},
    "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:3": ([], ["Add[d, Multiply[e, x]]"], _W_LN_PARTS_X),
    **{r: ([], [cut, _CXN], _W_LN_PARTS.format(z)) for cut, z, rules in (
        ("Add[1, Multiply[e, x, Power[d, -1]]]", "1 + e x/d", (
            "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:4",
            f"rubi@{RELEASE}:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m:7")),
        ("Add[1, Multiply[e, Power[x, r], Power[d, -1]]]", "1 + e x^r/d", (
            "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:4",
            "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:5",
            f"rubi@{RELEASE}:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m:6",
            f"rubi@{RELEASE}:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:7")),
        ("Add[1, Multiply[d, Power[Multiply[e, Power[x, r]], -1]]]", "1 + d/(e x^r)", (
            "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:8",
            "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:14")))
       for r in rules},
    **{f"rubi:3 Logarithms/{r}": ([], ["Add[1, Multiply[e1, e2, Power[Multiply[d1, d2], -1], Power[x, 2]]]"], _TWO_FACTORS) for r in (
        "3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:14", "3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:15")},
    **{r: ([], [y, arg], _W_LN_PARTS.format(z)) for y, z, arg, rules in (
        (_Y_ABX, "-(b c - a d)/(d (a + b x))", _LN_RATIO, (f"rubi:{_3_2_1}:7",)),
        (_Y_ABX, "-(b c - a d)/(d (a + b x))", _LN_TWO_POWERS, (f"rubi:{_3_2_1}:8",)),
        (_Y_CDX, "(b c - a d)/(b (c + d x))", _LN_RATIO, (f"rubi:{_3_2_1}:9",)),
        (_Y_CDX, "(b c - a d)/(b (c + d x))", _LN_TWO_POWERS, (f"rubi:{_3_2_1}:10",)),
        (_FGX, "f + g x", _LN_RATIO, (f"rubi:{_3_2_1}:11", f"rubi@{RELEASE}:{_3_2_1}.m:12")),
        (_FGX, "f + g x", _LN_TWO_POWERS, (f"rubi:{_3_2_1}:12", f"rubi@{RELEASE}:{_3_2_1}.m:13")),
        (_GHX, "g + h x", _LOG_ARGUMENT, (f"rubi:{_3_2_3}:3", f"rubi:{_3_2_3}:6", f"rubi@{RELEASE}:{_3_2_3}.m:3",
                                          f"rubi@{RELEASE}:{_3_2_3}.m:7"))) for r in rules},
    f"rubi:{_3_2_2}:2": ([], [_LN_TWO_POWERS], _LN_CUT),
    **{f"rubi:{_3_2_2}:{n}": ([], [f"Multiply[{_ABX}, Power[{_CDX}, -1]]"], _W_RATIO_POWER,
                              _C_RATIO_POWER) for n in (5, 6)},
    **{f"rubi:{_3_2_3}:{n}": ([], [f"Power[{_ABX}, Multiply[p, r]]", f"Power[{_CDX}, Multiply[q, r]]", _ABX, _CDX, _LOG_ARGUMENT],
                              _W_SPLIT_POWERS, _C_SPLIT_POWERS) for n in (5, 9)},
    f"rubi:{_3_2_3}:13": ([], [_ABX, _CDX, _LOG_ARGUMENT], _W_SPLIT_LOG),
    f"rubi:{_3_3}:4": ([], ["x"], _LN_X_CUT),
    **{r: ([], [_Y_FGX, _CDEX], _W_LN_PARTS.format("e (f + g x)/(e f - d g)")) for r in (
        f"rubi:{_3_3}:6", f"rubi:{_3_3}:8", f"rubi@{RELEASE}:{_3_3}.m:6", f"rubi@{RELEASE}:{_3_3}.m:8")},
    **{f"rubi:{_3_3}:{n}": ([], [_CDEX], _LN_CUT) for n in (9, 53)},
    f"rubi:{_3_3}:17": ([], ["Add[1, Multiply[g1, g2, Power[Multiply[f1, f2], -1], Power[x, 2]]]"], _W_ROOT_FACTOR),
    f"rubi:{_3_3}:38": ([], ["x", _CDEX], _LN_X_CUT),
    f"rubi:{_3_3}:40": ([], ["x", _CDEX, "Multiply[h, Power[Add[i, Multiply[j, x]], m]]"], _LN_X_CUT),
    f"rubi:{_3_3}:43": ([], ["Add[i, Multiply[j, x]]", "Multiply[h, Power[Add[i, Multiply[j, x]], m]]"],
                        _W_LN_PARTS.format("i + j x")),
    f"rubi:{_3_4}:13": ([], [_FGX, "Multiply[c, Power[Add[d, Multiply[e, Power[x, n]]], p]]"], _W_LN_PARTS.format("f + g x")),
    f"rubi:{_3_5}:2": ([], ["x", "Multiply[c, Power[Log[Multiply[d, Power[x, n]]], p]]", "Multiply[d, Power[x, n]]"], _LN_X_CUT),
    f"rubi:{_3_5}:8": ([], ["Add[1, Multiply[e, Power[d, -1], Power[Power[F, Multiply[c, Add[a, Multiply[b, x]]]], n]]]",
                            "Add[d, Multiply[e, Power[Power[F, Multiply[c, Add[a, Multiply[b, x]]]], n]]]"],
                       _W_LN_PARTS.format("1 + e (F^(c (a + b x)))^n/d")),
    **{r: ([], [_LN_ROOT.format(m)], _LN_CUT) for r, m in (
        (f"rubi:{_3_5}:9", "Multiply[b, x], "), (f"rubi:{_3_5}:10", ""), (f"rubi@{RELEASE}:{_3_5}.m:17", ""),
        (f"rubi:{_3_5}:11", "Multiply[b, x], "), (f"rubi:{_3_5}:12", ""), (f"rubi@{RELEASE}:{_3_5}.m:19", ""))},
    **{f"rubi:{_3_5}:{n}": ([], [f"Add[Multiply[a, Power[x, m]], Multiply[b, Power[Log[{_CXN}], q]]]", _CXN],
                            _W_LN_PARTS.format("a x^m + b ln(c x^n)^q")) for n in (14, 17, 18, 19)},
    f"rubi:{_3_5}:22": ([], [_CXN], _LN_CUT),
    f"rubi:{_3_5}:44": ([], ["Multiply[a, Power[x, n]]"], _LN_CUT, _INNER_JUMPS),
    "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:4":
        ([], ["Log[Multiply[c, x]]", "Multiply[c, x]"], _LN_CUT),
    "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:2":
        ([], ["Multiply[c, x]"], _LN_CUT),
    "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:32":
        ([], ["Multiply[d, Add[e, Multiply[f, Power[x, m]]]]", _CXN], _LN_CUT),
    **{f"rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:{n}": ([], [_CXN], _LN_CUT)
       for n in (36, 38, 39)},
    "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:17":
        ([], [f"Add[1, Multiply[g, {_ABX}, Power[{_CDX}, -1]]]", _LOG_ARGUMENT], _LN_CUT),
    "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:19":
        ([], [_LOG_ARGUMENT], _LN_CUT),
    "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:3":
        ([], ["Multiply[c, Add[d, Multiply[e, Power[x, n]]]]"], _LN_CUT),
}
