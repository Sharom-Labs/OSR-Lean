"""Cuts of inverse trigonometric results and their substitutions."""

from __future__ import annotations

from .config import RELEASE
from .cut_terms import (_ABX, _ARCTAN_AS_LOGS, _ARCTAN_AS_LOGS_NOTE, _ARCTAN_BODY, _ARCTAN_CUT,
                        _ARCTAN_LN_CUT, _CONJUGATE_BODY, _CX, _CXN, _CX_INVERSE, _F_POWER,
                        _INTEGRAND_JUMPS, _JUMPS_BY_PI, _LN_JUMP, _LN_OF_INVERSE, _LN_X,
                        _LOG_RESULT, _NO_POWER, _NO_ROOT, _OVER_ROOT, _SQUARE, _SQUARE_INVERSE,
                        _TWO_LINEAR, _513, _516, _532, _533, _534, _537, _551, _5_3, _751)
from .elliptic_cuts import _1112

_ARCTAN_BODIES = [
    ([_SQUARE], [*(f"rubi:{_533}:{n}" for n in (9, 11)),
                 *(f"rubi:{_534}:{n}" for n in (9, 11, 15, 23, 27, 29, 31, 33, 47, 51, 55, 59, 61, 63, 65, 67, 69, 71,
                                                73, 75, 97, 103, 154)),
                 *(f"rubi@{RELEASE}:{_534}.m:{n}" for n in (39, 63, 79, 83, 105, 113))]),
    ([_SQUARE_INVERSE], [*(f"rubi:{_533}:{n}" for n in (10, 12)),
                         *(f"rubi:{_534}:{n}" for n in (16, 24, 34, 46, 48, 52, 56, 60, 62, 66, 72, 74, 76, 98, 104, 155)),
                         f"rubi@{RELEASE}:{_534}.m:114"]),
    (["Add[1, Power[Power[Multiply[a, x], -1], 2]]"], [f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:{n}"
                                                             for n in (*range(42, 45), 46, 50, 51, 53, 55, *range(56, 62), *range(65, 69))]),
    (["Add[1, Power[Multiply[a, x], 2]]"], [f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:{n}"
                                                for n in (*range(1, 7), *range(11, 16), *range(19, 25), 28)]),
    (["Add[1, Power[Multiply[c, Add[a, Multiply[b, x]]], 2]]"], [f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:{n}"
                                                                for n in (35, 36, 37)]),
    (["Add[1, Power[Add[a, Multiply[b, x]], 2]]"], [f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:38"]),
    *(([f"Add[1, Power[{f}[{_ABX}], 2]]"], [f"rubi:{_5_3}5.3.7 Miscellaneous inverse tangent:{n}"])
      for f, n in (("Tanh", 47), ("Coth", 49))),
    ([f"Add[1, Power[{_ABX}, 2]]"], [f"rubi:{_5_3}5.3.7 Miscellaneous inverse tangent:74"]),
    ([f"Add[1, Power[Power[{_ABX}, -1], 2]]"], [f"rubi:{_5_3}5.3.7 Miscellaneous inverse tangent:75"]),
    (["Add[1, Power[Add[c, Multiply[d, x]], 2]]"], [f"rubi:{_5_3}5.3.5 u (a+b arctan(c+d x))^p:7"]),
    (["Add[1, Power[Power[Add[c, Multiply[d, x]], -1], 2]]"], [f"rubi:{_5_3}5.3.5 u (a+b arctan(c+d x))^p:8"]),
    ([_SQUARE_INVERSE, _SQUARE], [f"rubi:{_534}:126"]),
    ([_SQUARE, _SQUARE_INVERSE], [f"rubi:{_534}:127"]),
    (["Add[1, Power[Multiply[c, Power[x, n]], 2]]"], [f"rubi:{_532}:5", f"rubi:{_532}:15", f"rubi:{_533}:15",
                                                         f"rubi@{RELEASE}:{_533}.m:17"]),
    (["Add[1, Power[Power[Multiply[c, Power[x, n]], -1], 2]]"], [f"rubi:{_532}:6", f"rubi:{_532}:16", f"rubi:{_533}:16"]),
    ([_SQUARE], [
        *(f"rubi@{RELEASE}:{_534}.m:{n}" for n in (7, 49, 89)),
        *(f"rubi:{_534}:{n}" for n in (5, 7, 43, 57, 79, 89, 91, 95, 109, 148, 152)),
    ]),
    ([_SQUARE_INVERSE], [
        *(f"rubi@{RELEASE}:{_534}.m:{n}" for n in (8, 14, 16, 34, 50, 72, 76, 78, 90, 98, 100, 102, 104)),
        *(f"rubi:{_534}:{n}" for n in (8, 26, 30, 32, 44, 58, 80, 110, 149, 153)),
    ]),
    ([f"Add[1, Power[{_OVER_ROOT}, 2]]"], [f"rubi@{RELEASE}:{_537}.m:17", f"rubi:{_537}:21", f"rubi:{_537}:23"]),
    ([f"Add[1, Power[Power[{_OVER_ROOT}, -1], 2]]"],
     [f"rubi:{_537}:18", f"rubi@{RELEASE}:{_537}.m:22", f"rubi@{RELEASE}:{_537}.m:24"]),
    ([_SQUARE], [*(f"rubi:{_534}:{n}" for n in (49, 53, 150)), *(f"rubi@{RELEASE}:{_534}.m:{n}" for n in (9, 41))]),
    ([_SQUARE_INVERSE], [*(f"rubi:{_534}:{n}" for n in (20, 38, 50, 54, 86, 151)),
                         *(f"rubi@{RELEASE}:{_534}.m:{n}" for n in (10, 43))]),
    ([f"Add[1, Power[{_OVER_ROOT}, 2]]"], [f"rubi:{_537}:13"]),
    ([f"Add[1, Power[Power[{_OVER_ROOT}, -1], 2]]"], [f"rubi@{RELEASE}:{_537}.m:14"]),
    (["Add[1, Power[Add[a, Multiply[b, Power[x, n]]], 2]]"], [f"rubi:{_537}:1", f"rubi:{_537}:5"]),
    (["Add[1, Power[Power[Add[a, Multiply[b, Power[x, n]]], -1], 2]]"], [f"rubi@{RELEASE}:{_537}.m:2", f"rubi:{_537}:6"]),
    *(([f"Add[1, Power[{f}[{_ABX}], 2]]"], [f"rubi:{_537}:{n}"]) for f, n in (("Tanh", 43), ("Coth", 45))),
    *(([f"Add[1, Power[Power[{f}[{_ABX}], -1], 2]]"], [f"rubi@{RELEASE}:{_537}.m:{n}" for n in ns])
      for f, ns in (("Tanh", (46, 50)), ("Coth", (48, 52)))),
    *(([f"Add[1, Power[Add[c, Multiply[d, {f}[{_ABX}]]], 2]]"], [f"rubi:{_537}:{n}" for n in ns])
      for f, ns in (("Tan", (27, 31, 35, 39)), ("Cot", (29, 33, 37, 41)), ("Tanh", (51, 55, 59, 63)), ("Coth", (53, 57, 61, 65)))),
    *(([f"Add[1, Power[Power[Add[c, Multiply[d, {f}[{_ABX}]]], -1], 2]]"], [f"rubi:{_537}:{n}" for n in ns])
      for f, ns in (("Tan", (28, 32, 36, 40)), ("Cot", (30, 34, 38, 42)), ("Tanh", (52, 56, 60, 64)), ("Coth", (54, 58, 62, 66)))),
]


INVERSE_TRIG_CUTS = {
    **{f"rubi:{_1112}:{n}": ([], [f"Multiply[k[a, b], {_ABX}]"],
                             "the result contains ln(k (a + b x)), which is not continuous where its "
                             "argument is a negative real number.", " The integrand is continuous there.")
       for n in (34, 35, 36, 37)},
    **{f"rubi:9 Miscellaneous/9.2 Piecewise linear functions:{n}": ([], [
        "Multiply[D[v, x], u, Power[Add[Multiply[D[v, x], u], Multiply[-1, D[u, x], v]], -1]]"],
        f"{f}(z) with {w} = b u/(b u - a v) in the result, for a = u' and b = v', is not continuous where this is "
        "a negative real number.", " There v is a negative real number, so √v and the integrand jump too.")
       for n, f, w in ((5, "arctan", "1 + z^2"), (6, "arctanh", "1 - z^2"))},
    **{f"rubi:9 Miscellaneous/9.2 Piecewise linear functions:{n}": ([], [
        "Add[1, Multiply[-1, D[v, x], u, Power[Multiply[D[u, x], v], -1]]]"],
        f"{f}(z) with {w} = 1 - b u/(a v) in the result, for a = u' and b = v', is not continuous where this is "
        "a negative real number.", " The integrand can be continuous there.")
       for n, f, w in ((9, "arctanh", "1 - z^2"), (10, "arctan", "1 + z^2"))},
    **{rule: ([], ["Multiply[Power[c, 2], Power[x, 2]]"],
              "the result contains √(c^2 x^2), which has no value where c^2 x^2 is a negative real number.", _NO_ROOT)
       for rule in (*(f"rubi:{_551}:{n}" for n in (21, 22, 31, 32, 33, 34)),
                    *(f"rubi@{RELEASE}:{_551}.m:{n}" for n in (15, 16, 25, 26)))},
    **{f"rubi:{section}:{n}": ([], ["Add[e, Multiply[d, Power[Power[x, 2], -1]]]"],
                               "the result contains √(e + d/x^2), which has no value where e + d/x^2 is a negative real number.",
                               _NO_ROOT) for section in (_551, _751) for n in (19, 20, 27, 28)},
    **{f"rubi:{_534}:{n}": ([], ["Add[1, Multiply[Power[c, 2], Power[x, 2]]]"],
                            "the result contains √(1 + c^2 x^2), which has no value where 1 + c^2 x^2 is a negative real number.",
                            _NO_ROOT) for n in (21, 87)},
    f"rubi:{_534}:25": ([], ["Add[1, Power[Multiply[c, x], 2]]"], _ARCTAN_CUT, _JUMPS_BY_PI),
    "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:1": (
        [], ["Add[a, Multiply[b, Asinh[Multiply[c, x]]]]"], _LN_OF_INVERSE.format("a + b arcsinh(c x)"), _LN_JUMP),
    **{f"rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n:{n}": (
        [], ["Add[a, Multiply[b, Acosh[Multiply[c, x]]]]"], _LN_OF_INVERSE.format("a + b arccosh(c x)"), _LN_JUMP)
       for n in (2, 3)},
    f"rubi:{_513}:1": ([], ["Add[a, Multiply[b, Asin[Multiply[c, x]]]]"], _LN_OF_INVERSE.format("a + b arcsin(c x)"), _LN_JUMP),
    **{f"rubi:{_534}:{n}": ([], [f"Multiply[k[a, b, c], Add[a, Multiply[b, Atan[{w}]]]]", f"Add[1, Power[{w}, 2]]"],
                            _ARCTAN_LN_CUT, _LN_JUMP + _JUMPS_BY_PI) for n, w in ((13, _CX), (14, _CX_INVERSE))},
    f"rubi:{_534}:125": ([], [*(f"Add[a, Multiply[b, Atan[{w}]]]" for w in (_CX, _CX_INVERSE)),
                              *(f"Add[1, Power[{w}, 2]]" for w in (_CX, _CX_INVERSE))],
                         _ARCTAN_LN_CUT, _LN_JUMP + _JUMPS_BY_PI),
    **{f"rubi:{_537}:{n}": ([], [t, f"Add[1, Power[{w}, 2]]"], _ARCTAN_LN_CUT, _LN_JUMP + _JUMPS_BY_PI) for n, t, w in (
        (15, "x", _OVER_ROOT), (16, "x", f"Power[{_OVER_ROOT}, -1]"), (19, f"Atan[{_OVER_ROOT}]", _OVER_ROOT),
        (20, f"Atan[Power[{_OVER_ROOT}, -1]]", f"Power[{_OVER_ROOT}, -1]"))},
    **{rule: ([], ["Add[d, Multiply[e, x]]", f"Add[1, Power[{w}, 2]]"], _ARCTAN_LN_CUT, _LN_JUMP + _JUMPS_BY_PI)
       for rule, w in ((f"rubi:{_533}:13", _CXN), (f"rubi@{RELEASE}:{_533}.m:13", _CXN), (f"rubi:{_533}:14", f"Power[{_CXN}, -1]"))},
    **{f"rubi:{path}:{n}": ([], [f"Add[1, Power[{w}, 2]]"], _ARCTAN_CUT, _JUMPS_BY_PI) for path, n, w in (
        (_534, 99, "Multiply[c, x]"), (_534, 101, "Power[Multiply[c, x], -1]"),
        (_534, 102, "Power[Multiply[c, x], -1]"),
        (f"{_5_3}5.3.6 Exponentials of inverse tangent", 62, "Power[Multiply[a, x], -1]"))},
    "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:17":
        ([], ["x"], _LN_X),
    **{rule: ([], ["Multiply[-1, Power[c, 2], Power[x, 2]]"],
              "the result contains √(-c^2 x^2), which has no value where c x is a real number other than 0.",
              _NO_ROOT + " For real c and x this is everywhere, so over ℝ the formula as RUBI writes it has no value.")
       for rule in (*(f"rubi:{_751}:{n}" for n in (22, 32, 34)),
                    *(f"rubi@{RELEASE}:{_751}.m:{n}" for n in (16, 26)))},
    f"rubi@{RELEASE}:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p.m:4":
        ([], ["Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]"],
         "the result contains the root of a + b x^(n - q) + c x^(2 (n - q)), which has no value where this term is a "
         "negative real number.", _NO_ROOT),
    "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:15": (
        [], ["Multiply[Add[u0, Multiply[u1, x]], Power[Add[v0, Multiply[v1, x]], -1]]"],
        "the new integral contains (u/v)^n, which has no value where u/v is a negative real number, unless n is an "
        "integer.", " The integrand has a value there."),
    "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:50": (
        [], ["Add[e, Multiply[f, x]]"],
        "the new integral contains (e + f x)^(m n), which has no value where e + f x is a negative real number, unless "
        "m n is an integer.", " The integrand can have a value there. Over ℝ these points are an interval, and the variant "
        "for ℝ has a condition on m and n instead."),
    "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:42": (
        [], ["Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]]]"],
        "the result and the new integral contain powers of a + b x^(s - r), which have no value where this term is a "
        "negative real number, unless m is an integer.", " The integrand has a value there."),
    **{rule: ([], cuts, _ARCTAN_BODY, _INTEGRAND_JUMPS) for cuts, rules in _ARCTAN_BODIES for rule in rules},
    **{f"rubi:{_537}:{n}": ([], [f"Add[1, Multiply[-1, ImaginaryI, {z}]]"], _ARCTAN_AS_LOGS, _ARCTAN_AS_LOGS_NOTE) for ns, z in (
        ((3,), "Add[a, Multiply[b, Power[x, n]]]"), ((4,), "Power[Add[a, Multiply[b, Power[x, n]]], -1]"),
        ((7, 9), f"Add[a, Multiply[b, {_F_POWER}]]"), ((8, 10), f"Power[Add[a, Multiply[b, {_F_POWER}]], -1]"),
        ((71,), "Add[v0, Multiply[v1, x]]")) for n in ns},
    **{f"rubi:{_534}:{n}": ([], [f"Add[1, Multiply[-1, ImaginaryI, {z}]]"], _ARCTAN_AS_LOGS, _ARCTAN_AS_LOGS_NOTE) for n, z in (
        (39, _CX), (40, _CX_INVERSE), (128, "Multiply[a, x]"), (129, "Power[Multiply[a, x], -1]"), (130, _CXN),
        (131, f"Power[{_CXN}, -1]"))},
    **{f"rubi:{path}:{n}": ([], [f"Add[1, Multiply[-1, ImaginaryI, {z}]]"], _ARCTAN_AS_LOGS, _ARCTAN_AS_LOGS_NOTE) for path, n, z in (
        (_532, 11, _CXN), (_532, 12, f"Power[{_CXN}, -1]"), (f"{_5_3}5.3.1 (a+b arctan(c x^n))^p", 3, _CXN),
        (f"{_5_3}5.3.1 (a+b arctan(c x^n))^p", 4, f"Power[{_CXN}, -1]"),
        (f"{_5_3}5.3.5 u (a+b arctan(c+d x))^p", 13, _ABX), (f"{_5_3}5.3.5 u (a+b arctan(c+d x))^p", 14, f"Power[{_ABX}, -1]"))},
    **{f"rubi:{_532}:{n}": ([], ["x", f"Add[1, Multiply[-1, ImaginaryI, {z}]]"],
                            "the result contains a ln(x), which jumps by 2 pi i a where x is a negative real number; and " + _ARCTAN_AS_LOGS,
                            _ARCTAN_AS_LOGS_NOTE + " The first exclusion is needed only for a ≠ 0.") for n, z in ((1, _CX), (2, _CX_INVERSE))},
    **{f"rubi:{_532}:{n}": ([], [square, cut],
                            f"arctan(z) has no value where 1 + z^2 is a negative real number, because it is not continuous there; and the result "
                            f"contains arctanh({y}), which has no value where {z} is a negative real number, although the integrand has a "
                            "value there.", _JUMPS_BY_PI) for n, square, cut, y, z in (
        (3, _SQUARE, "Multiply[ImaginaryI, c, x]", "1 - 2/(1 + i c x)", "i c x"),
        (4, _SQUARE_INVERSE, "Multiply[-1, ImaginaryI, c, x]", "1/(1 - 2/(1 + i c x))", "-i c x"))},
    **{rule: ([], [f"Add[1, Power[{w}, 2]]"], _ARCTAN_CUT, _JUMPS_BY_PI) for rule, w in (
        (f"rubi@{RELEASE}:{_532}.m:7", _CXN), (f"rubi@{RELEASE}:{_532}.m:8", f"Power[{_CXN}, -1]"),
        (f"rubi@{RELEASE}:{_5_3}5.3.1 (a+b arctan(c x^n))^p.m:1", _CXN),
        (f"rubi@{RELEASE}:{_5_3}5.3.1 (a+b arctan(c x^n))^p.m:2", f"Power[{_CXN}, -1]"))},
    **{rule: ([], ["Add[Multiply[Power[b, 2], d], Multiply[Power[a, 2], Power[x, 2]], Multiply[2, a, b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]"],
              "the result contains the square root of b^2 d + a^2 x^2 + 2 a b √(c + d x^2), which has no value where this is a negative "
              "real number.", _NO_ROOT) for rule in (f"rubi@{RELEASE}:{_516}.m:36", f"rubi:{_516}:37")},
    **{f"rubi:{_551}:{n}": ([], [f"Add[1, Multiply[{f}Add[e, {s}Sqrt[Add[Multiply[-1, Power[c, 2], Power[d, 2]], Power[e, 2]]]{q}], "
                                 f"Power[E, Multiply[ImaginaryI, {g}[Multiply[c, x]]]], Power[Multiply[c, d], -1]]]"
                                 for s, q in (("Multiply[-1, ", "]"), ("", ""))]
                            + [f"Add[1, {h}Power[E, Multiply[2, ImaginaryI, {g}[Multiply[c, x]]]]{k}]"],
                            "the result contains three logarithms, which are not continuous where their arguments are negative real numbers, "
                            "although the integrand has a value there.", _LN_JUMP) for n, f, g, h, k in (
        (11, "", "Asec", "", ""), (12, "Multiply[-1, ImaginaryI], ", "Acsc", "Multiply[-1, ", "]"))},
    f"rubi:{_751}:11": ([], [f"Add[1, Multiply[Add[e, {s}Sqrt[Add[Multiply[-1, Power[c, 2], Power[d, 2]], Power[e, 2]]]{q}], "
                             "Power[Multiply[c, d, Power[E, Asech[Multiply[c, x]]]], -1]]]" for s, q in (("Multiply[-1, ", "]"), ("", ""))]
                        + ["Add[1, Multiply[1, Power[Power[E, Multiply[2, Asech[Multiply[c, x]]]], -1]]]"], _LOG_RESULT),
    f"rubi:{_751}:13": ([], [f"Add[1, Multiply[-1, Add[e, {s}Sqrt[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]]]{q}], "
                             "Power[E, Acsch[Multiply[c, x]]], Power[Multiply[c, d], -1]]]" for s, q in (("Multiply[-1, ", "]"), ("", ""))]
                        + ["Add[1, Multiply[-1, Power[E, Multiply[2, Acsch[Multiply[c, x]]]]]]"], _LOG_RESULT),
    f"rubi:{_533}:1": ([], [_SQUARE], _ARCTAN_CUT, _JUMPS_BY_PI + " The logarithm in the result has no other jump: where its argument "
                       "is a negative real number, c x is on the cut of the arctangent."),
    f"rubi:{_533}:2": ([], ["Multiply[2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]", _SQUARE_INVERSE], _ARCTAN_LN_CUT,
                       _LN_JUMP + _JUMPS_BY_PI),
    f"rubi:{_533}:3": ([], [_SQUARE, _TWO_LINEAR], _ARCTAN_LN_CUT, _LN_JUMP + _JUMPS_BY_PI),
    f"rubi:{_533}:4": ([], [_SQUARE_INVERSE, "Multiply[2, Power[Add[1, Multiply[-1, ImaginaryI, c, x]], -1]]", _TWO_LINEAR],
                       _ARCTAN_LN_CUT, _LN_JUMP + _JUMPS_BY_PI),
    **{rule: ([], ["Add[2, Multiply[-2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]]", square], _ARCTAN_LN_CUT,
              _LN_JUMP + _JUMPS_BY_PI)
       for rule, square in ((f"rubi:{_534}:3", _SQUARE), (f"rubi@{RELEASE}:{_534}.m:4", _SQUARE_INVERSE))},
    f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:71": (
        [], ["Multiply[ImaginaryI, c, Add[a, Multiply[b, x]]]", "Add[1, Power[Power[Multiply[c, Add[a, Multiply[b, x]]], -1], 2]]"],
        "the integrand contains an arctangent that jumps, or the result has a power of i c (a + b x) where this is a negative real "
        "number. The power has no value there, unless the exponent is an integer, although the integrand has one.", _NO_POWER),
    f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:74": (
        [], ["Add[1, Multiply[-1, ImaginaryI, Add[a, Multiply[b, x]]]]", "Add[-1, Multiply[ImaginaryI, Add[a, Multiply[b, x]]]]",
             "Add[1, Power[Power[Add[a, Multiply[b, x]], -1], 2]]"],
        "the integrand contains an arctangent that jumps, or the result has powers of 1 - i (a + b x) and -1 + i (a + b x) where one of "
        "them is a negative real number. The power has no value there, unless the exponent is an integer, although the integrand can "
        "have one.", _NO_POWER),
    **{f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:{n}": (
        [], [f"Add[1, Power[{z}, 2]]"], f"the result contains arctan({w}), which has no value where 1 + ({w})^2 is a negative real number, "
        "although the integrand can have one there.", " There the new integral has no value, so the exclusion is necessary.") for n, z, w in (
        (41, "Multiply[a, x]", "a x"), (70, f"Multiply[c, {_ABX}]", "c (a + b x)"))},
    **{f"{r}:{_5_3}5.3.6 Exponentials of inverse tangent{n}": ([], [cut], _CONJUGATE_BODY.format(w),
                                                              _NO_POWER) for r, n, cut, w in (
        ("rubi", ":29", "Add[1, Power[Multiply[a, x], 2]]", "1 + (a x)^2"),
        ("rubi", ":32", "Add[1, Power[Power[Multiply[a, x], -1], 2]]", "1 + 1/(a x)^2"))},
    **{f"{r}:{_5_3}5.3.6 Exponentials of inverse tangent{n}": ([], ["x", "Add[1, Power[Multiply[a, x], 2]]"],
        "the new integral has a power of x and powers of the factors 1 - i a x and 1 + i a x of 1 + (a x)^2. They have no "
        "value where x or the factor is a negative real number, unless the exponent is an integer, although the integrand "
        "can have one there.", _NO_POWER) for r, n in (("rubi", ":33"), (f"rubi@{RELEASE}", ".m:35"))},
}
