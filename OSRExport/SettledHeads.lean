import OSR.Heads.AppellF1
import OSR.Heads.Atan2
import OSR.Heads.BesselJ
import OSR.Heads.CoshIntegral
import OSR.Heads.CosIntegral
import OSR.Heads.EllipticE
import OSR.Heads.EllipticPi
import OSR.Heads.Erfc
import OSR.Heads.Erfi
import OSR.Heads.ExpIntegralE
import OSR.Heads.FresnelC
import OSR.Heads.FresnelS
import OSR.Heads.Gamma
import OSR.Heads.Hypergeometric2F1
import OSR.Heads.HypergeometricPFQ
import OSR.Heads.Identity
import OSR.Heads.IncompleteGamma
import OSR.Heads.LogGamma
import OSR.Heads.LogIntegral
import OSR.Heads.PolyGamma
import OSR.Heads.ProductLog
import OSR.Heads.RePolyLog
import OSR.Heads.SinhIntegral
import OSR.Heads.SinIntegral
import OSR.Heads.Zeta
import OSR.MappingEvidence.EllipticIntegrals
import OSR.MappingEvidence.Heads
import OSR.MappingEvidence.InverseFunctions
import OSR.MappingEvidence.MonomialBinomialDivision
import OSR.MappingEvidence.OffCutComplex
import OSR.MappingEvidence.SumDiff
import OSR.Toolkit.RePolyLogLimit

/-!
# The head symbols whose meaning is settled

A head symbol has its meaning in `OSR/Heads/`.  Its mapping is `provisional` until it has an entry here,
which says where the meaning comes from and what was checked.  There are two kinds:

* a **standard** meaning: `source` names the definition it follows (DLMF, an OpenMath CD, or the
  documentation of Mathematica), and the properties in `obligations` are proved;
* a **convention** of OSR (`convention := true`): the symbol is OSR's own, or OSR reads RUBI's test on
  values where RUBI looks at the form of an expression.  `source` says what the convention is.

"Settled" means that this project checked the meaning against the source.  It does not mean that
somebody outside the project reviewed it, and it does not mean that the conditions of a rule are as
weak as possible.

`openQuestions` has the heads that are not settled, each with the reason.  At present there are none: for EllipticPi over ℂ
OSR had to choose between functions that differ, and its entry states the choice as a convention.
-/

namespace OSRExport

open OSR

/-- The evidence for the meaning of a head symbol. -/
structure SettledHead where
  symbol : OpenMathSymbol
  domains : List Domain := [.real, .complex]
  /-- The meaning is OSR's own convention, not one that a source defines. -/
  convention : Bool := false
  /-- The definition that the meaning follows, or the convention in words. -/
  source : String
  /-- Whether `scripts/check_definitions.py` compares the function with other implementations. -/
  numeric : Bool := false
  obligations : List Obligation := []
  /-- A difference from another system that a user must know. -/
  note : String := ""

/-- What the export says about how the meaning was checked; the documentation of the head follows. -/
def SettledHead.text (s : SettledHead) : String :=
  let kind := if s.convention then "OSR's own convention: " else "Standard meaning, checked by this project against its source: "
  let numeric := if s.numeric then " Compared with mpmath and Wolfram Engine at random points, among them \
    points beside the branch cuts and large arguments (data/definition-checks.tsv)." else ""
  kind ++ s.source ++ numeric ++ (if s.note.isEmpty then "" else " " ++ s.note)

def SettledHead.assurance (s : SettledHead) : Assurance :=
  if s.obligations.isEmpty then .reviewed else .formallyRelated

private def extensionAgreementObligation (n : Lean.Name) (note : String := "") : Obligation :=
  { cmp := "(real/complex agreement)", theoremName := n, note := note }

private def propertyObligation (cmp : String) (n : Lean.Name) (note : String := "") : Obligation :=
  { cmp, theoremName := n, note }

private def monomialBinomialDomain : String :=
  "Both heads have values over R and C when x, a and b have values, m is an integer, d is a natural number \
  (including 0), and b is nonzero. For m < 0, x and a must also be nonzero, even if d = 0. For m >= 0, \
  x = 0 and a = 0 are allowed: the sum then uses ordinary nonnegative powers, including 0^0 = 1. \
  The heads do not divide by a + b x^d; that divisor must be nonzero only in the reconstruction identity."

/-- The settled heads. -/
def settledHeads : List SettledHead := [
  /- Functions defined by an integral -/
  { symbol := ⟨"rubi1", "Erf"⟩, source := "DLMF 7.2.1.", numeric := true,
    obligations := [propertyObligation "erf' z = 2/√π e^(-z²)" ``Heads.hasDerivAt_complexErf, extensionAgreementObligation ``Heads.complexErf_ofReal] },
  { symbol := ⟨"rubi1", "Erfc"⟩, source := "DLMF 7.2.2.", numeric := true,
    obligations := [propertyObligation "erfc' z = -2/√π e^(-z²)" ``Heads.hasDerivAt_complexErfc, extensionAgreementObligation ``Heads.complexErfc_ofReal] },
  { symbol := ⟨"rubi1", "Erfi"⟩, source := "Mathematica's Erfi, erf(i z)/i, with erf as in DLMF 7.2.1.", numeric := true,
    obligations := [propertyObligation "erfi z = -i erf(i z)" ``Heads.complexErfi_eq_neg_I_mul_complexErf, extensionAgreementObligation ``Heads.complexErfi_ofReal] },
  { symbol := ⟨"rubi1", "FresnelS"⟩, source := "DLMF 7.2.8, with the factor π/2 in the integrand.", numeric := true,
    obligations := [propertyObligation "S' z = sin(π z²/2)" ``Heads.hasDerivAt_complexFresnelS, extensionAgreementObligation ``Heads.complexFresnelS_ofReal] },
  { symbol := ⟨"rubi1", "FresnelC"⟩, source := "DLMF 7.2.7, with the factor π/2 in the integrand.", numeric := true,
    obligations := [propertyObligation "C' z = cos(π z²/2)" ``Heads.hasDerivAt_complexFresnelC, extensionAgreementObligation ``Heads.complexFresnelC_ofReal] },
  { symbol := ⟨"rubi1", "SinIntegral"⟩, source := "DLMF 6.2.9.", numeric := true,
    obligations := [propertyObligation "Si' z = sin z / z" ``Heads.hasDerivAt_complexSinIntegral, extensionAgreementObligation ``Heads.complexSinIntegral_ofReal] },
  { symbol := ⟨"rubi1", "SinhIntegral"⟩, source := "DLMF 6.2.15.", numeric := true,
    obligations := [propertyObligation "Shi' z = sinh z / z" ``Heads.hasDerivAt_complexSinhIntegral, extensionAgreementObligation ``Heads.complexSinhIntegral_ofReal] },
  { symbol := ⟨"rubi1", "CosIntegral"⟩, source := "DLMF 6.2.13, the principal value; undefined on the cut (-∞, 0].", numeric := true,
    obligations := [propertyObligation "Ci' z = cos z / z" ``Heads.hasDerivAt_complexCosIntegral, extensionAgreementObligation ``Heads.complexCosIntegral_ofReal] },
  { symbol := ⟨"rubi1", "CoshIntegral"⟩, source := "DLMF 6.2.16, the principal value; undefined on the cut (-∞, 0].", numeric := true,
    obligations := [propertyObligation "Chi' z = cosh z / z" ``Heads.hasDerivAt_complexCoshIntegral, extensionAgreementObligation ``Heads.complexCoshIntegral_ofReal] },
  { symbol := ⟨"rubi1", "ExpIntegralEi"⟩, numeric := true,
    source := "DLMF 6.2.5 over ℝ (a principal value for x > 0); over ℂ Mathematica's ExpIntegralEi, undefined on the cut (-∞, 0].",
    note := "For x < 0 the real function has a value and the complex one, on its cut, has none.",
    obligations := [propertyObligation "Ei' z = e^z / z" ``Heads.hasDerivAt_complexExpIntegralEi,
      propertyObligation "Ei' x = e^x / x" ``Heads.hasDerivAt_realExpIntegralEi, extensionAgreementObligation ``Heads.complexExpIntegralEi_ofReal "for x > 0"] },
  { symbol := ⟨"rubi1", "LogIntegral"⟩, numeric := true,
    source := "DLMF 6.2.8, li x = Ei(ln x); over ℂ Mathematica's LogIntegral, undefined on the cut (-∞, 1].",
    note := "For 0 < x < 1 the real function has a value and the complex one, on its cut, has none.",
    obligations := [propertyObligation "li' z = 1 / ln z" ``Heads.hasDerivAt_complexLogIntegral,
      propertyObligation "li' x = 1 / ln x" ``Heads.hasDerivAt_realLogIntegral, extensionAgreementObligation ``Heads.complexLogIntegral_ofReal "for x > 1"] },
  /- The gamma function and its relatives -/
  { symbol := ⟨"hypergeo0", "gamma"⟩, numeric := true,
    source := "the OpenMath CD hypergeo0 (whose integral has the misprint e^(-z) for e^(-t)) and DLMF 5.2.1; the values are Mathlib's Gamma.",
    obligations := [propertyObligation "gamma(z) = int_0^infinity t^(z-1) e^(-t) dt" ``MappingEvidence.complex_gamma_eq_integral "for Re z > 0",
      propertyObligation "gamma(x) = int_0^infinity t^(x-1) e^(-t) dt" ``MappingEvidence.real_gamma_eq_integral "for x > 0",
      propertyObligation "gamma(z + 1) = z gamma(z)" ``Complex.Gamma_add_one "for z ≠ 0", extensionAgreementObligation ``Complex.Gamma_ofReal] },
  { symbol := ⟨"rubi1", "Gamma"⟩, source := "DLMF 8.2.2, the principal value; undefined on the cut (-∞, 0] unless a is a positive integer.", numeric := true,
    obligations := [extensionAgreementObligation ``Toolkit.complexIncompleteGamma_ofReal] },
  { symbol := ⟨"rubi1", "ExpIntegralE"⟩, source := "DLMF 8.19.1, the principal value.", numeric := true,
    obligations := [propertyObligation "E_n' z = -E_(n-1) z" ``Heads.hasDerivAt_complexExpIntegralE, extensionAgreementObligation ``Heads.complexExpIntegralE_ofReal] },
  { symbol := ⟨"rubi1", "LogGamma"⟩, numeric := true,
    source := "Mathematica's LogGamma, the integral of ψ (DLMF 5.2.2) from 1; undefined on the cut (-∞, 0].",
    note := "It is not log Γ(z), which has other cuts.",
    obligations := [propertyObligation "exp(LogGamma z) = Γ(z)" ``Heads.exp_complexLogGamma,
      propertyObligation "LogGamma x = ln Γ(x)" ``Heads.realLogGamma_eq_log_gamma "for x > 0", extensionAgreementObligation ``Heads.complexLogGamma_ofReal] },
  { symbol := ⟨"rubi1", "PolyGamma"⟩, numeric := true,
    source := "DLMF 5.2.2 and 5.15 for the orders 0, 1, 2, …; Mathematica's PolyGamma for the orders -1, -2, ….",
    obligations := [propertyObligation "d/dz PolyGamma[n, z] = PolyGamma[n + 1, z]" ``Toolkit.hasDerivAt_complexPolyGamma,
      extensionAgreementObligation ``Toolkit.complexPolyGamma_ofReal] },
  { symbol := ⟨"rubi1", "Zeta"⟩, source := "DLMF 25.11.1 for Re s > 1, and its continuation in s; for Re a > 0 only.", numeric := true,
    obligations := [propertyObligation "ζ(s, 1) = ζ(s)" ``Toolkit.hurwitzZetaContinuation_one "for s ≠ 1", extensionAgreementObligation ``Toolkit.hurwitzZetaContinuation_ofReal] },
  /- Series -/
  { symbol := ⟨"rubi1", "BesselJ"⟩, source := "DLMF 10.2.2, the principal value; the values are Mathlib's besselJ.", numeric := true,
    obligations := [extensionAgreementObligation ``Toolkit.besselJ_ofReal] },
  { symbol := ⟨"rubi1", "PolyLog"⟩, source := "DLMF 25.12.10 for |z| < 1, and its continuation; undefined on the cut [1, ∞).", numeric := true,
    obligations := [propertyObligation "Li_s z = Σ z^n / n^s" ``Heads.hasSum_complexPolyLog "for |z| < 1",
      propertyObligation "z Li_s' z = Li_(s-1) z" ``Heads.hasDerivAt_complexPolyLog, extensionAgreementObligation ``Heads.complexPolyLog_ofReal] },
  { symbol := ⟨"osr1", "re_polylog"⟩, domains := [.real], convention := true, numeric := true,
    source := "a symbol of OSR, the real part of the principal polylogarithm for a real argument, also on the cut, where both limits have the same real part.",
    obligations := [propertyObligation "limit of Re Li_2" ``Toolkit.tendsto_re_complexPolyLog_two, propertyObligation "limit of Re Li_3" ``Toolkit.tendsto_re_complexPolyLog_three,
      propertyObligation "limit of Re Li_4" ``Toolkit.tendsto_re_complexPolyLog_four] },
  { symbol := ⟨"rubi1", "ProductLog"⟩, source := "DLMF 4.13.1, the principal branch; undefined on the cut (-∞, -1/e].", numeric := true,
    obligations := [propertyObligation "W e^W = z" ``Heads.complexProductLog_mul_exp, propertyObligation "W(y e^y) = y" ``Heads.realProductLog_of_mul_exp_self "for real y > -1",
      extensionAgreementObligation ``Heads.complexProductLog_ofReal] },
  { symbol := ⟨"rubi1", "Hypergeometric2F1"⟩, source := "DLMF 15.2.1, the principal branch, for c = b + 1 or c = a + 1 only; undefined on the cut [1, ∞).", numeric := true,
    obligations := [propertyObligation "the sum of the hypergeometric series" ``Toolkit.hypergeometric2F1_eq_mathlib_of_norm_lt_one "for |z| < 1",
      extensionAgreementObligation ``Toolkit.hypergeometric2F1_ofReal] },
  { symbol := ⟨"rubi1", "HypergeometricPFQ"⟩, source := "DLMF 16.2.1, for p ≤ q, and for the one form of ₃F₂ that RUBI uses, undefined on its cut [1, ∞).", numeric := true,
    obligations := [propertyObligation "the sum of the series of ₃F₂" ``Toolkit.specialHypergeometric3F2_hasSum "for |z| < 1",
      extensionAgreementObligation ``Toolkit.hypergeometricPFQ_ofReal, extensionAgreementObligation ``Toolkit.specialHypergeometric3F2_ofReal] },
  { symbol := ⟨"rubi1", "AppellF1"⟩, source := "DLMF 16.13.1 and 16.15.1, for c = a + 1 only; undefined for x or y on the cut [1, ∞).", numeric := true,
    obligations := [propertyObligation "F₁(a; b, 0; a + 1; x, y) = ₂F₁(b, a; a + 1; x)" ``Toolkit.appellF1_second_exponent_zero, extensionAgreementObligation ``Toolkit.appellF1_ofReal] },
  /- Elliptic integrals -/
  { symbol := ⟨"rubi1", "EllipticF"⟩, source := "DLMF 19.2.4, with m = k².", numeric := true,
    obligations := [propertyObligation "dF/dφ = 1/√(1 - m sin² φ)" ``Heads.hasDerivAt_complexEllipticF, extensionAgreementObligation ``Heads.complexEllipticF_ofReal,
      propertyObligation "Legendre's F(φ, k) for real φ and m = k² < 1" ``MappingEvidence.complexEllipticF_eq_legendre_integral] },
  { symbol := ⟨"rubi1", "EllipticE"⟩, source := "DLMF 19.2.5, with m = k².", numeric := true,
    obligations := [propertyObligation "dE/dφ = √(1 - m sin² φ)" ``Heads.hasDerivAt_complexEllipticE, extensionAgreementObligation ``Heads.complexEllipticE_ofReal,
      propertyObligation "Legendre's E(φ, k) for real φ and m = k² < 1" ``MappingEvidence.complexEllipticE_eq_legendre_integral] },
  { symbol := ⟨"rubi1", "EllipticPi"⟩, domains := [.real], numeric := true,
    source := "DLMF 19.2.7, with n = α² and m = k²; for n > 1 the Cauchy principal value, by the change of characteristic of DLMF 19.7.8.",
    note := "That the formula for n > 1 is the principal value is not proved in Lean.",
    obligations := [propertyObligation "dΠ/dφ = 1/((1 - n sin² φ) √(1 - m sin² φ))" ``Heads.hasDerivAt_realEllipticPi,
      propertyObligation "Legendre's Π(φ, α², k) for n = α² < 1 and m = k² < 1" ``MappingEvidence.realEllipticPi_eq_legendre_integral] },
  { symbol := ⟨"rubi1", "EllipticPi"⟩, domains := [.complex], convention := true, numeric := true,
    source := "the integral of 1/((1 - n sin² θ) √(1 - m sin² θ)) from 0 to φ, along the real axis to the multiple of π nearest to Re φ, and from there \
      through the points θ with sin θ = t sin φ for t from 0 to 1. For real n > 1 the part along the real axis meets poles, and it is the Cauchy principal value, the \
      mean of the values for n + i0 and n - i0, so that the function extends the real one. Without a value where 1 - n sin² φ or 1 - m sin² φ is in (-∞, 0].",
    note := "For |Re φ| < π/2 it is the second form of DLMF 19.2.7, the integral in t = sin θ along the segment from 0 to sin φ, as Carlson's form (DLMF 19.25.14) and \
      mpmath have it. For real n > 1 and |Re φ| > π/2 mpmath takes one of the two values whose mean this is. Mathematica's EllipticPi has further jumps, where the integrand is continuous: at some points \
      it differs by the residue π √n / √((1 - n) (n - m)), for example at (n, φ, m) = (1.29, 1.5 + 0.4 i, -1.89) and (-2.79, 0.54 + 0.99 i, 0.18 - 2.4 i). \
      That the formula for real n > 1 is the principal value is not proved in Lean.",
    obligations := [propertyObligation "dΠ/dφ = 1/((1 - n sin² φ) √(1 - m sin² φ))" ``Heads.hasDerivAt_complexEllipticPi, extensionAgreementObligation ``Heads.complexEllipticPi_ofReal,
      propertyObligation "Legendre's Π(φ, α², k) for real φ, n = α² < 1, and m = k² < 1" ``MappingEvidence.complexEllipticPi_eq_legendre_integral] },
  /- Functions of two values -/
  { symbol := ⟨"rubi1", "Atan2"⟩, numeric := true,
    source := "Mathematica's ArcTan[x, y], x first. Over ℝ: the angle of the point (x, y) in (-π, π], Mathlib's Complex.arg(x + i y); no value at (0, 0). \
      Over ℂ: -i ln((x + i y)/√(x² + y²)), with the principal logarithm and square root, and without a value on their branch cuts, where x² + y² or (x + i y)/√(x² + y²) is in (-∞, 0].",
    note := "For real x < 0 and y = 0 the function over ℝ has the value π, and the function over ℂ has no value.",
    obligations := [propertyObligation "√(x² + y²) cos θ = x over ℝ" ``Heads.sqrt_mul_cos_realAtan2, propertyObligation "√(x² + y²) sin θ = y over ℝ" ``Heads.sqrt_mul_sin_realAtan2,
      propertyObligation "√(x² + y²) cos θ = x over ℂ" ``Heads.radius_mul_cos_complexAtan2, propertyObligation "√(x² + y²) sin θ = y over ℂ" ``Heads.radius_mul_sin_complexAtan2,
      propertyObligation "for real x and y the function over ℂ has a value where x > 0 or y ≠ 0" ``Heads.complexAtan2Domain_ofReal, extensionAgreementObligation ``Heads.complexAtan2_ofReal] },
  { symbol := ⟨"arith1", "gcd"⟩, numeric := true,
    source := "the OpenMath CD arith1: the greatest common divisor, here of two integers; Mathlib's Int.gcd.",
    note := "gcd(0, 0) is 0, as in Mathlib and Mathematica, although the CD says that a gcd is positive. No value if an argument is not an integer.",
    obligations := [propertyObligation "it divides both, every common divisor divides it, and it is 0 only for (0, 0)" ``MappingEvidence.gcd_intValue_is_greatest_common_divisor] },
  /- Sums and derivatives -/
  { symbol := ⟨"arith1", "sum"⟩, source := "the OpenMath CDs arith1 and interval1: sum(integer_interval(a, b), λk. u) is the sum of u over the integers k with a ≤ k ≤ b; 0 if there is none.",
    note := "a must be an integer and b a rational number; u must have a value at each of these k.",
    obligations := [propertyObligation "n in integer_interval(a, b) iff n in Z, a ≤ n, and n ≤ b" ``MappingEvidence.mem_sumRange_iff,
      propertyObligation "the sum over integer_interval(m, n)" ``MappingEvidence.finiteSumMeaning_eq_sum_Icc] },
  { symbol := ⟨"calculus1", "diff"⟩, source := "the OpenMath CD calculus1: diff(λx. u)(t) is the derivative of u at t, where u is defined near t and differentiable at t.",
    obligations := [propertyObligation "diff(f)(t) = f'(t)" ``MappingEvidence.derivativeMeaning_hasDerivAt,
      propertyObligation "diff(lambda y:a(y) + b(y))(x) = diff(lambda y:a(y))(x) + diff(lambda y:b(y))(x)" ``MappingEvidence.derivativeMeaning_add,
      propertyObligation "diff(lambda y:a(y) * b(y))(x) = diff(lambda y:a(y))(x) * b(x) + a(x) * diff(lambda y:b(y))(x)" ``MappingEvidence.derivativeMeaning_mul] },
  /- Constants and numbers -/
  { symbol := ⟨"nums1", "gamma"⟩, source := "the OpenMath CD nums1 and DLMF 5.2.3; Mathlib's eulerMascheroniConstant.",
    obligations := [propertyObligation "gamma = limit_(m -> infinity)(sum_(j ranges from 1 to m)(1/j) - ln m)" ``MappingEvidence.tendsto_harmonic_sub_log_eulerMascheroniConstant] },
  { symbol := ⟨"nums1", "i"⟩, domains := [.complex], source := "the OpenMath CD nums1, the square root of -1; Mathlib's Complex.I.",
    obligations := [propertyObligation "i^2 = -1" ``Complex.I_sq] },
  { symbol := ⟨"combinat1", "binomial"⟩, source := "the OpenMath CD combinat1; for natural numbers only.",
    obligations := [propertyObligation "binomial(n,m) = n!/(m!*(n-m)!)" ``MappingEvidence.choose_natValue_eq_factorial_div "for m ≤ n"] },
  { symbol := ⟨"osr1", "binomial_sum"⟩, convention := true,
    source := "a symbol of OSR, the sum of the binomial theorem. binomial_sum(u, w, p) is the sum over k from 0 to p of binomial(p, k) * u^(p - k) * w^k. Here u and w are the two terms of a sum and p is its exponent; p must be a natural number, 0 included. All powers in the sum have natural numbers as exponents, and a power with the exponent 0 is 1, also for u = 0 or w = 0.",
    note := "It has a value wherever u and w have values and p is a natural number. It is undefined for every other p, such as -1 or 1/2.",
    obligations := [propertyObligation "binomial_sum(u, w, p) = Σ binomial(p, k) u^(p - k) w^k, k from 0 to p" ``MappingEvidence.binomialSumValue_natCast_eq_choose_sum "for a natural number p",
      propertyObligation "binomial_sum(u, w, p) = (u + w)^p" ``Heads.binomial_sum_value_natCast "for a natural number p"] },
  { symbol := Heads.monomialQuotientSymbol, domains := [.real, .complex], convention := true,
    source := "The Laurent quotient Q(x, a, b, m, d) for the monomial x^m and binomial a + b x^d. \
      For d = 0, Q = 0. Otherwise write m = d n + j with 0 <= j < d, and put y = x^d and r = -a/b. \
      Set S(N) = sum of y^i r^(N-1-i) for i = 0 through N-1, with the empty sum S(0) = 0. \
      If n >= 0, Q = x^j S(n)/b. If n < 0, set k = -n and take Q = -x^j S(k)/(b (y r)^k).",
    note := monomialBinomialDomain,
    obligations := [propertyObligation "Q = 0 for d = 0; otherwise Q is the signed finite geometric sum" ``MappingEvidence.monomial_binomial_quotient_eq_sum,
      propertyObligation "Q + R/(a + b x^d) = x^m/(a + b x^d)" ``MappingEvidence.monomial_binomial_heads_division "where the heads have values and a + b x^d is nonzero"] },
  { symbol := Heads.monomialRemainderSymbol, domains := [.real, .complex], convention := true,
    source := "The remainder R(x, a, b, m, d) for the monomial x^m and binomial a + b x^d. \
      For d = 0, R = x^m. Otherwise write m = d n + j with 0 <= j < d and put r = -a/b. \
      Then R = x^j r^n; for n < 0 the power r^n means 1/r^(-n). This is one term, not a sum of powers.",
    note := monomialBinomialDomain,
    obligations := [propertyObligation "R = x^m for d = 0; otherwise R = x^j (-a/b)^n" ``MappingEvidence.monomial_binomial_remainder_eq_power,
      propertyObligation "Q + R/(a + b x^d) = x^m/(a + b x^d)" ``MappingEvidence.monomial_binomial_heads_division "where the heads have values and a + b x^d is nonzero"] },
  { symbol := ⟨"osr1", "multiple_angle_sum"⟩, convention := true,
    source := "a symbol of OSR, a power of a + b cos(z) as a sum of cosines of multiple angles. multiple_angle_sum(a, b, z, p) is the sum over j from 0 to p and k from 0 to j of binomial(p, j) * binomial(j, k) * a^(p - j) * b^j * 2^(-j) * cos((j - 2 k) z). Here z is the angle and p is the exponent; p must be a natural number, 0 included. The powers of a and b have natural numbers as exponents, and a power with the exponent 0 is 1, also for a = 0 or b = 0. With a = 0 and b = 1 it is the sum for cos(z)^p.",
    note := "It has a value wherever a, b, and z have values and p is a natural number. It is undefined for every other p, such as -1 or 1/2. For a sine, use sin(z) = cos(z - pi/2).",
    obligations := [propertyObligation "multiple_angle_sum(a, b, z, p) = Σ Σ binomial(p, j) binomial(j, k) a^(p - j) b^j 2^(-j) cos((j - 2 k) z), j from 0 to p, k from 0 to j" ``MappingEvidence.multipleAngleSumValue_natCast_eq_double_sum "for a natural number p",
      propertyObligation "multiple_angle_sum(a, b, z, p) = (a + b cos(z))^p" ``Heads.multiple_angle_sum_value_natCast "for a natural number p"] },
  { symbol := ⟨"osr1", "multiple_angle_product_sum"⟩, convention := true,
    source := "a symbol of OSR, a product of powers of two cosines as a sum of cosines. multiple_angle_product_sum(y, m, z, n) is the sum over j from 0 to m and k from 0 to n of binomial(m, j) * binomial(n, k) * 2^(-m - n) * cos((m - 2 j) y + (n - 2 k) z). Here y and z are the angles, and m and n are their exponents; m and n must be natural numbers, 0 included.",
    note := "It has a value wherever y and z have values and m and n are natural numbers. It is undefined for every other m or n. For a sine, use sin(z) = cos(z - pi/2).",
    obligations := [propertyObligation "multiple_angle_product_sum(y, m, z, n) = Σ Σ binomial(m, j) binomial(n, k) 2^(-m - n) cos((m - 2 j) y + (n - 2 k) z), j from 0 to m, k from 0 to n" ``MappingEvidence.multipleAngleProductSumValue_natCast_eq_double_sum "for natural numbers m and n",
      propertyObligation "multiple_angle_product_sum(y, m, z, n) = cos(y)^m cos(z)^n" ``Heads.multiple_angle_product_sum_value_natCast "for natural numbers m and n"] },
  { symbol := ⟨"rubi1", "Numerator"⟩, source := "the numerator of a rational number in lowest terms with a positive denominator; undefined where the value is not rational.",
    obligations := [propertyObligation "the numerator of p/q is p, for coprime p and q > 0" ``MappingEvidence.rat_value_div_eq_of_coprime] },
  { symbol := ⟨"rubi1", "Denominator"⟩, source := "the positive denominator of a rational number in lowest terms; undefined where the value is not rational.",
    obligations := [propertyObligation "the denominator of p/q is q, for coprime p and q > 0" ``MappingEvidence.rat_value_div_eq_of_coprime] },
  { symbol := ⟨"rubi1", "IntPart"⟩, domains := [.real], source := "Mathematica's IntegerPart, rounding toward 0.",
    note := "RUBI's IntPart goes by the form of an expression: IntPart[Pi] is 0. No rule is stated with this symbol.",
    obligations := [propertyObligation "|v - IntPart v| < 1, with the sign of v" ``MappingEvidence.abs_sub_intPart_lt_one_and_same_sign] },
  { symbol := ⟨"rubi1", "FracPart"⟩, domains := [.real], source := "Mathematica's FractionalPart, v - IntPart v.",
    note := "RUBI's FracPart goes by the form of an expression: FracPart[Pi] is Pi. No rule is stated with this symbol.",
    obligations := [propertyObligation "|FracPart v| < 1, with the sign of v" ``MappingEvidence.abs_sub_intPart_lt_one_and_same_sign] },
  /- Polynomials -/
  { symbol := ⟨"rubi1", "PolyQ"⟩, convention := true,
    source := "PolyQ(P) says that the values of P are those of a polynomial. RUBI's test looks at the form of P. It also accepts some expressions without this property, such as (x^2 - 1)/(x - 1), which has no value at x = 1." },
  { symbol := ⟨"rubi1", "Coeff"⟩, source := "the coefficient of x^k of the polynomial that has the values of P.",
    obligations := [propertyObligation "P(v) = Σ Coeff(P, k) v^k, k ≤ Expon(P)" ``MappingEvidence.polynomial_function_eq_sum_coeff_mul_pow] },
  { symbol := ⟨"rubi1", "Expon"⟩, source := "the degree of the polynomial that has the values of P; undefined for the zero polynomial.",
    obligations := [propertyObligation "Coeff(P, Expon(P)) ≠ 0, and the later coefficients are 0" ``MappingEvidence.coeff_natDegree_ne_zero_and_coeff_above_eq_zero] },
  { symbol := ⟨"rubi1", "PolynomialQuotient"⟩, source := "the quotient of the division of polynomials with remainder; undefined for the divisor 0.",
    obligations := [propertyObligation "P = Q PolynomialQuotient(P, Q) + PolynomialRemainder(P, Q)" ``MappingEvidence.polynomial_function_eq_mul_quotient_add_remainder,
      propertyObligation "the remainder has a smaller degree than Q" ``MappingEvidence.degree_polynomial_remainder_lt] },
  { symbol := ⟨"rubi1", "PolynomialRemainder"⟩, source := "the remainder of the division of polynomials; undefined for the divisor 0.",
    obligations := [propertyObligation "P = Q PolynomialQuotient(P, Q) + PolynomialRemainder(P, Q)" ``MappingEvidence.polynomial_function_eq_mul_quotient_add_remainder,
      propertyObligation "the remainder has a smaller degree than Q" ``MappingEvidence.degree_polynomial_remainder_lt] },
  /- Conditions on functions: symbols of OSR -/
  { symbol := ⟨"osr1", "identity"⟩, convention := true, source := "two functions are defined everywhere and equal." },
  { symbol := ⟨"osr1", "constant"⟩, convention := true, source := "a function is defined everywhere and has one value." },
  { symbol := ⟨"osr1", "agree"⟩, convention := true, source := "two functions are equal at every point where both are defined. It holds of two functions that are nowhere defined together." },
  { symbol := ⟨"osr1", "differentiable"⟩, convention := true, source := "a function is differentiable at every point near which it is defined." },
  { symbol := ⟨"osr1", "piecewiseLinear"⟩, convention := true, source := "one constant other than 0 is the derivative of a function at every point near which it is defined." },
  { symbol := ⟨"osr1", "nonconstant"⟩, convention := true, source := "a function is constant near no point near which it is defined.",
    obligations := [propertyObligation "x has this property" ``MappingEvidence.not_eventually_eq_self] },
  { symbol := ⟨"osr1", "defined_near"⟩, convention := true, source := "for a function u of y and a function y of x: at every point near which u(y(x)) is defined, u is defined near the value of y.",
    obligations := [propertyObligation "every u that is defined everywhere has this property" ``MappingEvidence.definedNear_of_defined_everywhere] },
  { symbol := Heads.offCutComplexSymbol, convention := true,
    source := "over ℂ a function is defined and its values are neither 0 nor negative real numbers; over ℝ the condition says nothing.",
    obligations := [propertyObligation "a constant c has this property over ℂ iff c ≠ 0 and c is not a negative real number" ``MappingEvidence.offCutComplex_const_iff,
      propertyObligation "the condition holds over ℝ" ``MappingEvidence.offCutComplex_real] },
  { symbol := ⟨"osr1", "open_domain"⟩, convention := true, source := "a function is defined near every point where it is defined.",
    obligations := [propertyObligation "it implies osr1#defined_near for every y" ``MappingEvidence.definedNear_of_openDomain] },
  { symbol := ⟨"osr1", "rewrites"⟩, convention := true, source := "for two functions f and g: near every point near which f is defined, g is defined and has the same value.",
    obligations := [propertyObligation "it follows from osr1#identity" ``MappingEvidence.rewrites_of_identity] },
  { symbol := ⟨"osr1", "apart"⟩, convention := true, source := "two functions differ at every point where both are defined." },
  { symbol := ⟨"osr1", "above"⟩, convention := true, source := "the difference of two functions is a positive real number at every point where both are defined." }]

/-- The evidence for a head in a domain, if its meaning is settled there. -/
def settled? (s : OpenMathSymbol) (d : Domain) : Option SettledHead :=
  settledHeads.find? fun h => h.symbol == s && h.domains.contains d

/-- The heads whose meaning is not settled: the domains, and the open question. -/
def openQuestions : List (OpenMathSymbol × List Domain × String) := []

/-- The open questions about a head in a domain. -/
def openQuestionsAbout (s : OpenMathSymbol) (d : Domain) : List String :=
  openQuestions.filterMap fun (t, ds, q) => if t == s && ds.contains d then some q else none

end OSRExport
