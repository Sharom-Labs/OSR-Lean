"""Head meanings and Rubi tests and programs the generator recognizes."""

from __future__ import annotations

import rubi_readings
import rubi_shapes

# ------------------------------------------------------------------ terms

OP1 = {
    "Sin": "sin", "Cos": "cos", "Tan": "tan", "Cot": "cot", "Sec": "sec", "Csc": "csc",
    "sin": "sin", "cos": "cos", "tan": "tan", "cot": "cot", "sec": "sec", "csc": "csc",
    "Sinh": "sinh", "Cosh": "cosh", "Tanh": "tanh", "Coth": "coth", "Sech": "sech", "Csch": "csch",
    "Asin": "arcsin", "Acos": "arccos", "Atan": "arctan", "Asinh": "arcsinh", "Acosh": "arccosh",
    "Atanh": "arctanh", "Log": "ln", "Exp": "exp", "Abs": "abs",
}
# Inverse functions Mathematica defines at the reciprocal: ArcCot[z] = ArcTan[1/z], …
RECIPROCAL_INVERSE = {"Acot": "arctan", "Acoth": "arctanh", "Asec": "arccos", "Acsc": "arcsin",
                      "Asech": "arccosh", "Acsch": "arcsinh"}
# Rubi helpers whose value is their (first) argument.
IDENTITY_HELPERS = {"Simp", "Simplify", "FullSimplify", "Together", "Cancel", "Expand",
                    "SimplifyIntegrand", "ExpandToSum", "ExpandIntegrand", "ExpandExpression",
                    "NormalizeIntegrand"}
# Of these, the ones whose second argument is the variable (or absent).
SPECIAL_FUNCTIONS = {
    "Erf", "Erfc", "Erfi", "FresnelS", "FresnelC", "SinIntegral", "CosIntegral", "SinhIntegral",
    "CoshIntegral", "ExpIntegralEi", "ExpIntegralE", "LogIntegral", "PolyLog", "Gamma", "LogGamma",
    "PolyGamma", "Zeta", "EllipticF", "EllipticE", "EllipticPi", "Hypergeometric2F1",
    "HypergeometricPFQ", "AppellF1", "ProductLog", "Atan2", "BesselJ", "EulerGamma", "Binomial",
    "Factorial",
}
HEURISTIC = {"SimplerQ", "SumSimplerQ", "SimplerSqrtQ", "NiceSqrtQ", "SimplerIntegrandQ"}
# Second batch: form tests that only ask whether a term is already written in a normal form
# (LinearMatchQ[u, x]: u matches a + b x syntactically); Rubi uses them to rewrite a term into
# that form, which leaves its value unchanged.
FORM_TESTS = {"LinearMatchQ", "QuadraticMatchQ"}
# Second batch: tests that a wildcard is a polynomial of a fixed degree in x, and the degree.
POLY_TESTS = {"LinearQ": 1, "QuadraticQ": 2}
# Second batch: Rubi's user options, which choose between equivalent forms of a result.
OPTIONS = {"$UseGamma"}
# Constructs left unsupported, and why (the reason in data/not-migrated.tsv).
# Rules that match any integrand (u_) and hand it to one of Rubi's programs, which returns the same
# function written differently: they say nothing about particular functions, so there is no claim to
# prove.  Program -> what it does.
PROGRAMS = {
    "IntSum": "integrates a sum term by term",
    "DeactivateTrig": "renames sin, cos, and the other trigonometric functions to Rubi's inert copies "
                      "of them",
    "TrigSimplify": "simplifies a trigonometric expression",
    "NormalizeIntegrand": "writes an expression in Rubi's normal form",
}
UNSUPPORTED_WHY = {
    "PolynomialQ": "PolynomialQ[u, x] lets u stand for a polynomial of any degree in x, which a v1 "
                   "metavariable (a value, not a function of x) cannot represent",
    "PolyQ": "PolyQ[u, x] lets u stand for a polynomial of any degree in x, which a v1 metavariable "
             "(a value, not a function of x) cannot represent",
    "Not[RationalQ]": "an irrationality condition (Not[RationalQ]); v1 has no condition for it, and "
                      "adding one changes the core condition type",
    "Denominator": "Denominator[m] is the least k > 0 with k m an integer; v1 conditions cannot "
                   "express that minimality (coprimality)",
    "FracPart": "FracPart[u] is the sum of the non-integer terms of u, which depends on how u is "
                "written, not only on its value",
    "IntPart": "IntPart[u] is the sum of the integer terms of u, which depends on how u is written, "
               "not only on its value",
    "HypergeometricPFQ": "uses HypergeometricPFQ with more upper than lower parameters, which has a cut "
                         "from z = 1 and no semantics in OSR except for the parameters 1, s, s; s + 1/2, s + 1",
    "PiecewiseLinearQ": "PiecewiseLinearQ[u, x] says that the derivative of u is constant between "
                        "jumps, which the rule needs and OSR has no condition for",
}

# ---- core v2 (docs/core-v2.md)
# Head symbols: (HeadSemantics constant, its module, the domains it has a meaning in).
HEADS = {
    "rubi1#PolyQ": ("OSR.Heads.isPolynomial", "OSR.Heads.Polynomial", ("real", "complex")),
    "rubi1#PolynomialQuotient": ("OSR.Heads.polynomialQuotient", "OSR.Heads.Polynomial", ("real", "complex")),
    "rubi1#PolynomialRemainder": ("OSR.Heads.polynomialRemainder", "OSR.Heads.Polynomial", ("real", "complex")),
    "rubi1#Coeff": ("OSR.Heads.polynomialCoefficient", "OSR.Heads.Polynomial", ("real", "complex")),
    "rubi1#Expon": ("OSR.Heads.polynomialDegree", "OSR.Heads.Polynomial", ("real", "complex")),
    "osr1#identity": ("OSR.Heads.identicallyEqual", "OSR.Heads.Identity", ("real", "complex")),
    "osr1#constant": ("OSR.Heads.constant", "OSR.Heads.Identity", ("real", "complex")),
    "rubi1#Denominator": ("OSR.Heads.denominator", "OSR.Heads.Rational", ("real", "complex")),
    "rubi1#Numerator": ("OSR.Heads.numerator", "OSR.Heads.Rational", ("real", "complex")),
    "nums1#i": ("OSR.Heads.imaginaryUnit", "OSR.Heads.ImaginaryUnit", ("complex",)),
    "hypergeo0#gamma": ("OSR.Heads.gamma", "OSR.Heads.Gamma", ("real", "complex")),
    "rubi1#Erf": ("OSR.Heads.erf", "OSR.Heads.Erf", ("real", "complex")),
    "rubi1#Erfc": ("OSR.Heads.erfc", "OSR.Heads.Erfc", ("real", "complex")),
    "rubi1#Erfi": ("OSR.Heads.erfi", "OSR.Heads.Erfi", ("real", "complex")),
    "rubi1#FresnelS": ("OSR.Heads.fresnelS", "OSR.Heads.FresnelS", ("real", "complex")),
    "rubi1#FresnelC": ("OSR.Heads.fresnelC", "OSR.Heads.FresnelC", ("real", "complex")),
    "rubi1#ProductLog": ("OSR.Heads.productLog", "OSR.Heads.ProductLog", ("real", "complex")),
    "rubi1#PolyLog": ("OSR.Heads.polyLog", "OSR.Heads.PolyLog", ("real", "complex")),
    "rubi1#EllipticF": ("OSR.Heads.ellipticF", "OSR.Heads.EllipticF", ("real", "complex")),
    "rubi1#EllipticE": ("OSR.Heads.ellipticE", "OSR.Heads.EllipticE", ("real", "complex")),
    "rubi1#EllipticPi": ("OSR.Heads.ellipticPi", "OSR.Heads.EllipticPi", ("real", "complex")),
    "rubi1#SinIntegral": ("OSR.Heads.sinIntegral", "OSR.Heads.SinIntegral", ("real", "complex")),
    "rubi1#CosIntegral": ("OSR.Heads.cosIntegral", "OSR.Heads.CosIntegral", ("real", "complex")),
    "rubi1#SinhIntegral": ("OSR.Heads.sinhIntegral", "OSR.Heads.SinhIntegral", ("real", "complex")),
    "rubi1#CoshIntegral": ("OSR.Heads.coshIntegral", "OSR.Heads.CoshIntegral", ("real", "complex")),
    "rubi1#ExpIntegralEi": ("OSR.Heads.expIntegralEi", "OSR.Heads.ExpIntegralEi", ("real", "complex")),
    "rubi1#LogIntegral": ("OSR.Heads.logIntegral", "OSR.Heads.LogIntegral", ("real", "complex")),
    "rubi1#Gamma": ("OSR.Heads.incompleteGamma", "OSR.Heads.IncompleteGamma", ("real", "complex")),
    "rubi1#ExpIntegralE": ("OSR.Heads.expIntegralE", "OSR.Heads.ExpIntegralE", ("real", "complex")),
    "rubi1#LogGamma": ("OSR.Heads.logGamma", "OSR.Heads.LogGamma", ("real", "complex")),
    "rubi1#PolyGamma": ("OSR.Heads.polyGamma", "OSR.Heads.PolyGamma", ("real", "complex")),
    "rubi1#Atan2": ("OSR.Heads.atan2", "OSR.Heads.Atan2", ("real", "complex")),
    "rubi1#Zeta": ("OSR.Heads.hurwitzZeta", "OSR.Heads.Zeta", ("real", "complex")),
    "rubi1#BesselJ": ("OSR.Heads.besselJ", "OSR.Heads.BesselJ", ("real", "complex")),
    "rubi1#HypergeometricPFQ": ("OSR.Heads.hypergeometricPFQ", "OSR.Heads.HypergeometricPFQ",
                                ("real", "complex")),
    "rubi1#Hypergeometric2F1": ("OSR.Heads.hypergeometric2F1", "OSR.Heads.Hypergeometric2F1",
                                ("real", "complex")),
    "rubi1#AppellF1": ("OSR.Heads.appellF1", "OSR.Heads.AppellF1", ("real", "complex")),
    "nums1#gamma": ("OSR.Heads.eulerGamma", "OSR.Heads.EulerGamma", ("real", "complex")),
    "calculus1#diff": ("OSR.Heads.derivative", "OSR.Heads.Derivative", ("real", "complex")),
}
HEADS.update(rubi_shapes.HEADS)
HEADS.update(rubi_readings.HEADS)
# Conditions that a rule leaves to an earlier one, which takes the other instances:
# legacy id -> (condition, earlier rule, the instances it takes, the condition in words).
EARLIER_RULES = {
    "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:12": (
        "NeQ[Add[a, b], 0]", "4.1.7 #7", "a + b = 0", "a + b ≠ 0"),
}
# Instances that a rule's pattern never sees, because Mathematica evaluates the integrand first:
# legacy id -> (condition, the evaluation, the condition in words).
EVALUATED_FIRST = {
    "rubi:8 Special functions/8.10 Bessel functions:3": (
        "Or[Not[IntegerQ[n]], GeQ[n, 0]]",
        "Mathematica evaluates BesselJ[-1, x] to -BesselJ[1, x], BesselJ[-2, x] to BesselJ[2, x], and "
        "so on, so RUBI's pattern never matches a negative integer n",
        "n ∉ ℤ or n ≥ 0"),
    "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:16": (
        "EqQ[b, 1]",
        "Mathematica evaluates (b Tan[u])^n to b^n Tan[u]^n for every integer n, and RUBI requires an "
        "odd n and takes the constant b^n out, so its pattern only ever matches b = 1; its result "
        "has no factor b^n and would be wrong for other b",
        "b = 1"),
}


POINT_HEADS = {"Denominator": "rubi1#Denominator", "Numerator": "rubi1#Numerator",
               "Gamma": "hypergeo0#gamma", "Erf": "rubi1#Erf", "Erfc": "rubi1#Erfc",
               "Erfi": "rubi1#Erfi", "FresnelS": "rubi1#FresnelS", "FresnelC": "rubi1#FresnelC",
               "ProductLog": "rubi1#ProductLog", "PolyLog": "rubi1#PolyLog",
               "EllipticF": "rubi1#EllipticF", "EllipticE": "rubi1#EllipticE",
               "EllipticPi": "rubi1#EllipticPi",
               "SinIntegral": "rubi1#SinIntegral", "CosIntegral": "rubi1#CosIntegral",
               "SinhIntegral": "rubi1#SinhIntegral", "CoshIntegral": "rubi1#CoshIntegral",
               "ExpIntegralEi": "rubi1#ExpIntegralEi", "LogIntegral": "rubi1#LogIntegral",
               "ExpIntegralE": "rubi1#ExpIntegralE",
               "LogGamma": "rubi1#LogGamma", "PolyGamma": "rubi1#PolyGamma",
               "Binomial": "combinat1#binomial", "Atan2": "rubi1#Atan2", "Zeta": "rubi1#Zeta", "BesselJ": "rubi1#BesselJ"}
# Point heads with more than one argument, and how many they take.
POINT_ARITY = {"PolyLog": 2, "EllipticF": 2, "EllipticE": 2, "EllipticPi": 3, "ExpIntegralE": 2,
               "PolyGamma": 2, "Binomial": 2, "Atan2": 2, "Zeta": 2, "BesselJ": 2}
# Guards: tests that only steer Rubi between rules by the form of terms and imply nothing about
# values (docs/core-v2.md, section 1); read as satisfied, whatever their polarity, and recorded
# in a `syntactic:` finding.
GUARDS = {"MatchQ", "SumQ", "NonsumQ", "InverseFunctionFreeQ", "FalseQ", "KnownSineIntegrandQ",
          "KnownSecantIntegrandQ", "KnownTangentIntegrandQ", "KnownCotangentIntegrandQ",
          "InertTrigFreeQ", "ComplexFreeQ", "CalculusFreeQ", "IntegralFreeQ", "AlgebraicFunctionQ"}
# Rubi's integrability tests (IntBinomialQ[a, b, c, n, m, p, x]: "(c x)^m (a + b x^n)^p is
# integrable in terms of non-hypergeometric functions"): they keep RUBI's recursion from ending in
# special functions and imply nothing about whether the rule's identity holds; read as satisfied
# and recorded in an `integrability:` finding. RUBI's pinned release does not define them (they
# come from its later maintenance revision), so they are not inlined.
INTEGRABILITY = {"IntBinomialQ", "IntQuadraticQ", "IntLinearQ"}
# Rubi's expansion helpers: each computes a term with the value of its arguments (u, or u v);
# read as that value and recorded in an `expansion:` finding (docs/core-v2.md, section 5).
EXPANSIONS = {"ExpandTrig", "ExpandTrigReduce", "ExpandTrigToExp", "TrigExpand", "ActivateTrig",
              "DeactivateTrig", "Factor", "Apart", "NormalizePowerOfLinear", "ExpandLinearProduct"}
# Rules with no instance over ℝ and the argument (the exporter makes the domain unsupported).
