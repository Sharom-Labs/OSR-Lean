"""Shared terms and explanations used by the branch-cut tables."""

from __future__ import annotations

# and 0 over C, and why.  Over C no open region may be left out, over R some interval must remain
# (`CalculusRule.HoldsForAllExponentsWithHeads`).
_CXN = "Multiply[c, Power[x, n]]"
_CDX = "Add[c, Multiply[d, x]]"
_ABX = "Add[a, Multiply[b, x]]"
_LOG_ARGUMENT = f"Multiply[e, Power[Multiply[f, Power[{_ABX}, p], Power[{_CDX}, q]], r]]"
_QUADRATIC_RATIO = ("Multiply[c, Add[a, Multiply[b, Power[x, 2]]], Power[Multiply[a, "
                    "Add[c, Multiply[d, Power[x, 2]]]], -1]]")
_LN_CUT = ("the integrand has a value where the argument of its logarithm is a negative real number, "
           "but the principal logarithm is not continuous there, so the result has no derivative.")
_LN_X = ("the result contains ln(x), which has no value over R for x < 0 and is not continuous over C "
         "on the negative real axis, although the integrand has a value there.")
_LN_X_ONLY = ("the result contains ln(x), which is not continuous over C on the negative real axis.  For b > 0 the "
              "integrand has the same cut, and for other b it has a value there.")
_JUMPS = (" The result jumps there (checked numerically at 12 random points of each cut, not proved in "
          "Lean), so the exclusion is necessary for general parameters.")
_NO_VALUE = (" There the new integral has no value by the definition of arctanh, so the exclusion is "
             "necessary.")
_LN_X_ZERO = _JUMPS + (" For a = 0 the logarithm drops out and over C nothing need be left out: see the variant "
              "zero_constant.  For a != 0 the result jumps by 2 pi i a on the whole cut, for all b and "
              "c, since its other terms are analytic there (an argument by hand, not proved in Lean); by it the "
              "two together give the exact range.")
_JUMPS_U = (" The condition on u has two solutions, and they are treated differently on the cut: for one of them the "
            "arctanh in the integrand has no value there, so nothing more is left out; for the other the "
            "result jumps (both checked numerically at 12 random points, not proved in Lean), so the "
            "exclusion is necessary.")
_ARCTAN_CUT = "arctan(z) has no value where 1 + z^2 is a negative real number, because it is not continuous there."
_ARCTAN_LN_CUT = (_ARCTAN_CUT + " ln(z) is not continuous where z is a negative real number, and the integrand has a value there.")
_JUMPS_ARCTAN = (" The result jumps there (checked numerically at 12 random points for each solution u of the "
                 "condition on u, not proved in Lean), so the exclusion is necessary for general parameters.")
_JUMPS_ARCTAN_U = (" The condition on u has two solutions. The result jumps on the cut of the arctangent for both, "
                   "and on the cut of ln(u) for one of them; for the other one the arctangent is on its cut "
                   "there too (checked numerically at 12 random points each, not proved in Lean). So the exclusion "
                   "is necessary for general parameters.")
_JUMPS_BY_PI = (" The arctangent, and with it the integrand, jumps there, so for general parameters no function has the "
                "integrand as its derivative there, and the exclusion is necessary (an argument by hand, not proved "
                "in Lean).")
_LN_OF_INVERSE = ("the result contains ln({0}), which is not continuous over C where {0} is a negative real number, "
                  "although the integrand has a value there.")
_LN_JUMP = (" The logarithm in the result jumps by 2 pi i there (an argument by hand, not proved in Lean), so the "
            "exclusion is necessary for general parameters.")
_CX, _CX_INVERSE = "Multiply[c, x]", "Power[Multiply[c, x], -1]"
_CXN = "Multiply[c, Power[x, n]]"
_W1 = "Multiply[2, Power[Add[1, Multiply[-1, ImaginaryI, c, x]], -1]]"
_W2 = ("Multiply[2, c, Add[d, Multiply[e, x]], Power[Multiply[Add[Multiply[c, d], Multiply[ImaginaryI, e]], "
       "Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]")
_ARCTAN_RESULT = (_ARCTAN_CUT + " The logarithms in the result are not continuous where their arguments are negative "
                  "real numbers, and the integrand has a value there.")
_JUMPS_RATIO = (" The result jumps there (checked numerically at 24 random points, not proved in Lean), so the "
                "exclusion is necessary for general parameters.")
_RATIO_SEGMENT = ("The arctanh(y) and PolyLog[2, y] in the result have no value where y is a real number of at least 1; "
                  "the integrand has a value there. ")
_JUMPS_SEGMENT = ("For a = 0 the values of the result on the two sides agree there, otherwise they differ (both "
                  "checked numerically at 12 random points, not proved in Lean).")
_ROOT_SEGMENT = (" The other expression, 1 + (c x)^2, leaves out nothing: where it is a negative real number or 0, "
                 "the root in the integrand has no value or is 0.")
_REAL_SEGMENT = (" Over ℝ the integrand itself needs |c x| < 1 and x to be nonzero, and y is at least 1 where c x < 0, so "
                 "c x > 0 is exactly the range where both the integrand and the result have values.")
_INTEGRAND_JUMPS = (" The integrand itself jumps there (checked numerically at 12 random points of each cut, not proved in "
                    "Lean). Over ℂ, a function that is not continuous at a point has no antiderivative near it (proved in "
                    "Lean: no_antiderivative_of_not_continuousAt in OSR/Toolkit/JumpNoAntiderivative.lean), so no formula "
                    "can hold near such a point: for general parameters the range is exact.")
_LN_BODY = ("ln(z) has a value where z is a negative real number, but it is not continuous there, and the integrand "
            "contains such a logarithm.")
_ARCTAN_BODY = ("arctan(z) has no value where 1 + z^2 is a negative real number, because it is not continuous there, and the "
                "integrand contains such an arctangent.")
_ARCTAN_AS_LOGS = ("the rule writes arctan(z) as (i/2) ln(1 - i z) - (i/2) ln(1 + i z). Where 1 - i z is a negative real number, that is "
                   "z = -i y with y > 1, the principal arctangent used here differs from this by pi, and the integrand has a value there.")
_ARCTAN_AS_LOGS_NOTE = (" The other half of the cut of the arctangent is not left out, since the formula holds there. With RUBI's own "
                        "arctangent, which has the other value on this half line, the two sides are equal there too.")
_LN_ARCTAN_BODY = ("ln(z) has a value where z is a negative real number, and arctan(z) where 1 + z^2 is one, but they are not "
                   "continuous there, and the integrand contains both.")
_3_1, _3_3, _3_4 = ("3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p", "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p",
                    "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p")
_7_3 = "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/"
_3_2 = "3 Logarithms/3.2"
_3_2_2 = f"{_3_2}.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p"
_3_2_1, _3_2_3 = (f"{_3_2}.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p",
                  f"{_3_2}.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s")
_LN_RATIO = "Multiply[e, Power[Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]], n]]"
_LN_PRODUCT = ("Multiply[e, Power[Multiply[f, Power[Add[a, Multiply[b, x]], p], "
               "Power[Add[c, Multiply[d, x]], q]], r]]")
_LN_LINEAR = "Multiply[c, Power[Add[d, Multiply[e, x]], n]]"
_LN_LINEAR_2 = "Multiply[h, Power[Add[i, Multiply[j, x]], m]]"
_LN_LINEAR_3 = "Multiply[h, Power[Add[f, Multiply[g, x]], m]]"
_LN_BINOMIAL = "Multiply[c, Power[Add[d, Multiply[e, Power[x, n]]], p]]"
_LN_SQUARE = "Add[f, Multiply[g, Power[x, 2]]]"
# Reduction formulas and other rules whose integrand has the cut: the arguments of its logarithms -> the rules.


_513 = "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n"
_5_3 = "5 Inverse trig functions/5.3 Inverse tangent/"
_532 = f"{_5_3}5.3.2 (d x)^m (a+b arctan(c x^n))^p"
_533, _534 = f"{_5_3}5.3.3 (d+e x)^m (a+b arctan(c x^n))^p", f"{_5_3}5.3.4 u (a+b arctan(c x))^p"
_537 = f"{_5_3}5.3.7 Miscellaneous inverse tangent"
_F_POWER = "Power[f, Add[c, Multiply[d, x]]]"
_SQUARE = "Add[1, Power[Multiply[c, x], 2]]"
_OVER_ROOT = "Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]"
_SQUARE_INVERSE = "Add[1, Power[Power[Multiply[c, x], -1], 2]]"
# The same for arctangents: 1 + z^2 for their arguments z -> the rules.


_CONJUGATE_BODY = ("the new integral has powers of two factors with the product {}, and one of them is a negative real number "
                   "where that product is one. The powers have no value there, unless the exponents are integers, although "
                   "the integrand can have one there.")


_SHIFTED = ("Multiply[2, c, Add[d, Multiply[e, x]], "
            "Power[Multiply[Add[Multiply[c, d], e], Add[1, Multiply[c, x]]], -1]]")
_SHIFTED_WHY = ("the second logarithm in the result has no value over ℝ where its argument is negative and is not "
                "continuous over ℂ where it is a negative real number, although the integrand has a value there.")
_SHIFTED_JUMP = (" So over ℝ the result has a value exactly on what is kept. Over ℂ it jumps there by "
                 "2 pi i (a - b w)^{p}/e with tanh(w) = c d/e (checked numerically at 12 random points, not proved in Lean), "
                 "so the exclusion is necessary unless a = b w.")
_ONE_LOG_JUMPS = (" The new integral is continuous there and the logarithm has the factor e/(2 c), so the result jumps by "
                  "pi i e/c, which is never 0 (an argument by hand, not proved in Lean): the range is exact.")
_LOG_OF_POWER = f"Multiply[d, Add[a, Multiply[b, Log[{_CXN}]]]]"
_SHIFTED_POWER = ("the integrand contains ln(c x^n), which is not continuous where c x^n is a negative real number, and the "
                  "result and the new integral contain (e x)^(b d n), which is not continuous where e x is a negative "
                  "real number unless b d n is an integer.")
_SHIFT_JUMPS = (" On the first cut the integrand itself jumps, and on the second one the new integrand does (both by the "
                "jump of ln, checked by hand). Over ℂ, a function that is not continuous at a point has no antiderivative "
                "near it (proved in Lean: no_antiderivative_of_not_continuousAt in OSR/Toolkit/JumpNoAntiderivative.lean). If "
                "m is not an integer, the integrand has no value on the second cut, so nothing is lost there; if b d n is "
                "an integer, the second cut is not needed: see the variant integer_shift. By this argument the "
                "two together give the exact range for general parameters.")
_SEVEN_LOGS = [
    "Multiply[-1, b, x, Power[a, -1]]", _ABX, _CDX, "Multiply[-1, d, x, Power[c, -1]]",
    f"Multiply[a, {_CDX}, Power[Multiply[c, {_ABX}], -1]]",
    f"Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], x, Power[Multiply[a, {_CDX}], -1]]",
    f"Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[b, {_CDX}], -1]]"]
_SEVEN_LOGS_WHY = (" The result jumps on six of the seven cuts (checked numerically at 14 random points of each, not proved in "
                   "Lean), so there the exclusion is necessary for general parameters. On the cut of "
                   "ln(-(b c - a d) x/(a (c + d x))) the jumps of this logarithm and of PolyLog[k, c (a + b x)/(a (c + d x))] "
                   "cancel (checked numerically in the same way); it is left out because in our definition PolyLog[k, z] has "
                   "no value where z is a real number of at least 1. With the principal value there, this cut "
                   "would not be needed.")
_551, _751 = ("5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n",
              "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.1 u (a+b arcsech(c x))^n")
_NO_ROOT = (" The integrand has a value there. The result has none, so for the formula as RUBI writes it the range "
            "is exact.")
# Rules with a factor that RUBI takes as it is: core v2 states it as an unknown function of x.
UNKNOWN_FACTORS = {*(f"rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:{n}"
                     for n in (87, 88, 89)), "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:7",
                   *(f"rubi:{_5_3}5.3.6 Exponentials of inverse tangent:{n}" for n in (48, 63)),
                   *(f"rubi:{_5_3}5.3.4 u (a+b arctan(c x))^p:{n}" for n in range(111, 115))}


_CUBIC = ("the result contains the square roots of these two terms, which have no value where the term is a negative real "
          "number or its denominator is 0.")
_TAKEN_OUT = ("the new integral has a power of the listed expression, which has no value where the expression is a "
              "negative real number, unless the exponent is an integer, although the integrand can have one there.")
_NO_POWER = " So the exclusion is necessary when the exponent is not an integer; for an integer exponent it is not."
_FIXED_POWER = " The exponent is not an integer, so the exclusion is necessary."
_W_NO_VALUE = " The result has no value there, so the exclusion is necessary."
_INNER_JUMPS = (" The logarithm jumps by 2 pi i there, and with it the point at which the new integral is taken (an argument by "
                "hand, not proved in Lean), so the exclusion is necessary for general functions f.")
_LN_JUMPS = " It jumps by 2 pi i there, so the exclusion is necessary."
_W_EI = ("the result contains ExpIntegralEi[{0}] with W = {1}, which has no value over C where its argument is a "
         "negative real number, although the integrand has a value there.")
_W_EXPEI = ("the result contains ExpIntegralEi[z] with z = {}, which has no value over C where z is a negative real "
            "number, although the integrand has a value there.")
_W_2F1 = ("the result contains Hypergeometric2F1 of z = -b F^(e (c + d x))/a, which has no value over C where 1 - z is a "
          "negative real number or 0 (unless the first parameter is 0, -1, -2, ...), although the integrand can have a value there.")
_W_LINEAR = "Multiply[f, g, Add[c, Multiply[d, x]], Log[F], Power[d, -1]]"
_W_LINEAR_NEG = "Multiply[-1, f, g, Log[F], Power[d, -1], Add[c, Multiply[d, x]]]"
_W_POWER = "Multiply[b, Power[Add[c, Multiply[d, x]], n], Log[F]]"
_W_POWER_NEG = "Multiply[-1, b, Power[Add[c, Multiply[d, x]], n], Log[F]]"
_W_SQUARE = "Multiply[Power[Add[b, Multiply[2, c, x]], 2], Log[F], Power[Multiply[4, c], -1]]"
_W_NESTED_NEG = "Multiply[-1, d, Power[Multiply[c, Power[Add[a, Multiply[b, x]], n]], m], Log[F]]"
_W_LN_PARTS = ("the result contains the logarithm of {}, which jumps by 2 pi i where that is a negative real number, "
               "although the integrand has a value there. The logarithm of the integrand jumps on its own cut.")
_W_LN_PARTS_X = ("the result contains the logarithm of d + e x, which jumps by 2 pi i where that is a negative real number, "
                 "although the integrand has a value there.")
_TWO_FACTORS = ("the result contains a power of 1 + e1 e2 x^2/(d1 d2), which is not continuous over C where that is a negative "
                "real number (unless the exponent is an integer), although the integrand can have a value there.")
_LN_TWO_POWERS = f"Multiply[e, Power[{_ABX}, n], Power[{_CDX}, mn]]"
_Y_ABX = f"Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[d, {_ABX}], -1]]"
_Y_CDX = f"Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[b, {_CDX}], -1]]"
_FGX, _GHX = "Add[f, Multiply[g, x]]", "Add[g, Multiply[h, x]]"
_W_RATIO_POWER = ("the new integral contains the power m of (a + b x)/(c + d x), which has no value over C where that is a "
                  "negative real number (unless m is an integer), although the integrand can have a value there.")
_C_RATIO_POWER = (" The integral has no value there (checked numerically at 12 random points, not proved in Lean), so the "
                  "exclusion is necessary for general parameters.")
_W_SPLIT_LOG = ("the result contains the logarithms of the two factors and of the whole product, each of which jumps by 2 pi i "
                "where its argument is a negative real number, although the integrand has a value there.")
_W_SPLIT_POWERS = ("the result contains the logarithms of (a + b x)^(p r), of (c + d x)^(q r), and of the whole product, each "
                   "of which jumps by 2 pi i where its argument is a negative real number, although the integrand has a "
                   "value there. For integers p and q the integrand also has a value where a + b x or c + d x is a negative "
                   "real number, but the two powers have none there (unless p r or q r is an integer).")
_C_SPLIT_POWERS = (" The result jumps on the cuts of the three logarithms and has no value on the cuts of the two powers "
                   "(checked numerically at 12 random points of each cut, not proved in Lean), so the exclusion is "
                   "necessary for general parameters.")
_CDEX = "Multiply[c, Power[Add[d, Multiply[e, x]], n]]"
_Y_FGX = f"Multiply[e, {_FGX}, Power[Add[Multiply[e, f], Multiply[-1, d, g]], -1]]"
_LN_X_CUT = _W_LN_PARTS.format("x")
_W_ROOT_FACTOR = ("the result contains the square root of 1 + g1 g2 x^2/(f1 f2), which has no value over C where that is a "
                  "negative real number, although the integrand can have a value there.")
_3_5 = "3 Logarithms/3.5 Miscellaneous logarithms"
_CXN = "Multiply[c, Power[x, n]]"
_LN_ROOT = "Add[d, Multiply[e, x], Multiply[f, Sqrt[Add[a, {}Multiply[c, Power[x, 2]]]]]]"
_W_GAMMA = ("the result contains Gamma[s, z] and a power of z with z = {}, which have no value over C where z is a "
            "negative real number (unless s is a positive integer), although the integrand has a value there.")
_W_LN = ("the result contains the logarithm of ProductLog[a x^n], which is not continuous over C where "
         "ProductLog[a x^n] is a negative real number, although the integrand has a value there.")
_516 = "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine"
_TWO_LINEAR = ("Multiply[2, c, Add[d, Multiply[e, x]], "
               "Power[Multiply[Add[Multiply[c, d], Multiply[ImaginaryI, e]], Add[1, Multiply[-1, ImaginaryI, c, x]]], -1]]")
_LOG_RESULT = ("a logarithm in the result has a value over ℂ where its argument is a negative real number, but it is not "
               "continuous there, although the integrand has a value there.")
