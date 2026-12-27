module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules022To024WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Integral shifts of powers with arbitrary exponents -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:94"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.conditions
      rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.body
        rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.result
      rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions, rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_real : rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_complex : rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

def rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents : CalculusRule := { rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion with
  id := "integration.rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:97"
  conditions := [] }

theorem rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents.conditions
      rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents.body rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents.result
      rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents, rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2) p = W1 at *
  generalize P.pow t (m + 1) = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  field_simp

theorem rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents_holds_real : rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents_holds_complex : rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
