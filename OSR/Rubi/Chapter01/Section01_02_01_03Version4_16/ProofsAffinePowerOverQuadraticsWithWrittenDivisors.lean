module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules055To082WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Lower an affine power divided by a quadratic without selection tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The recurrence lowering the affine exponent needs only its written divisors. -/
def rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction with
    id := "integration.rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:62"
    conditions := [.ne (.var "c") (.int 0), .ne (.var "m") (.int 0)] }

private theorem rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.body
        rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.result
      rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn3, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  field_simp
  subst hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors_holds_real : rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors_holds_complex : rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    AllConditionsHold .real .real (fun _ => 1) rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real (fun _ => 1) rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real (fun _ => 1) rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule062LinearPowerTimesLinearOverQuadraticReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast]
  intro _
  exact ⟨1, by norm_num⟩

/-- The recurrence lowering the affine exponent needs only its written divisors. -/
def rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction with
    id := "integration.rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:63"
    conditions := [.ne (.var "c") (.int 0), .ne (.var "m") (.int 0)] }

private theorem rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.body
        rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.result
      rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn2, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  field_simp
  subst hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors_holds_real : rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors_holds_complex : rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    AllConditionsHold .real .real (fun _ => 1) rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real (fun _ => 1) rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real (fun _ => 1) rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast]
  intro _
  exact ⟨1, by norm_num⟩

end OSR.Rubi
