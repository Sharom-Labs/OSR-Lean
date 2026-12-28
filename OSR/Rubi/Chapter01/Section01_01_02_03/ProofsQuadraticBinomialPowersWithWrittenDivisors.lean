module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.ReductionFormula

@[expose] public noncomputable section

/-! # Quadratic binomial recurrences with exact integer shifts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written recurrence without exponent-routing tests. -/
def rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors : CalculusRule := { rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m:6"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 1)) (.int 0)] }

private theorem rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors.body
      rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors.result rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, h4⟩ := hcs
  obtain ⟨hA, hC⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  refine ⟨⟨hA.mono fun x h => K.defined_add_neg_one h, hC.mono fun x h =>
    K.defined_add_neg_one h⟩, fun Φ h1 => ⟨⟨⟨hA, hC⟩, Or.inl h4⟩, ?_⟩⟩
  refine (((((hasDerivAt_id' t).mul (Toolkit.hasDerivAt_pow_even_quadratic K hA.self_of_nhds)).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hC.self_of_nhds)).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one p hA0, K.pow_add_neg_one p hC0]
  have key : (a + b * t ^ 2) * (c + d * t ^ 2) + 2 * p * t ^ 2 *
      (b * (c + d * t ^ 2) + d * (a + b * t ^ 2)) + 4 * a * c * p =
        (a + b * t ^ 2) * (c + d * t ^ 2) * (4 * p + 1) := by
    linear_combination -2 * p * t ^ 2 * hrel
  generalize P.pow (a + b * t ^ 2) p = U
  generalize P.pow (c + d * t ^ 2) p = V
  trans U * V * ((a + b * t ^ 2) * (c + d * t ^ 2) + 2 * p * t ^ 2 *
      (b * (c + d * t ^ 2) + d * (a + b * t ^ 2)) + 4 * a * c * p) /
        ((a + b * t ^ 2) * (c + d * t ^ 2) * (4 * p + 1))
  · generalize hz : a + b * t ^ 2 = z at hA0 ⊢
    generalize hw : c + d * t ^ 2 = w at hC0 ⊢
    generalize hs : 4 * p + 1 = s at h4 ⊢
    field_simp
    ring
  · rw [key]
    generalize hz : a + b * t ^ 2 = z at hA0 ⊢
    generalize hw : c + d * t ^ 2 = w at hC0 ⊢
    generalize hs : 4 * p + 1 = s at h4 ⊢
    field_simp

theorem rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_real :
    rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "d" then -1 else if k = "p" then 0 else 1
    (∀ c ∈ rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1/2) rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_complex :
    rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "d" then -1 else if k = "p" then 0 else 1
    (∀ c ∈ rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1/2) rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

/-- The written recurrence without exponent-routing tests. -/
def rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors : CalculusRule := { rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:24"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions
      rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors.body
        rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors.result
      rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hg1, hg2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (p + 1) = P.pow (c + d * t ^ 2) p * (c + d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) p = W4 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  generalize hz2 : c + d * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_real :
    rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1/2) rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_complex :
    rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1/2) rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

/-- The written recurrence without exponent-routing tests. -/
def rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors : CalculusRule := { rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:30"
  conditions := [.eq (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions
      rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors.body
        rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors.result
      rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn3, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t ^ 2) (q + (-1)) = P.pow (c + d * t ^ 2) q / (c + d * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (c + d * t ^ 2) q = W3 at *
  generalize P.pow (a + b * t ^ 2) p = W4 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  generalize hz2 : c + d * t ^ 2 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_real :
    rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "p" then -3/2 else if k = "q" then 0 else 1
    (∀ c ∈ rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1/2) rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_complex :
    rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "p" then -3/2 else if k = "q" then 0 else 1
    (∀ c ∈ rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1/2) rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

/-- The written recurrence without exponent-routing tests. -/
def rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors : CalculusRule := { rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m:19"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.conditions rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.body rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.result rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors, rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H2, H3, H7⟩ := hc
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨hp1.1, ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (H7)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (H7)⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors_holds_real :
    rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "p" then 0 else 1
    (∀ c ∈ rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1/2) rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors, rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors_holds_complex :
    rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "p" then 0 else 1
    (∀ c ∈ rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1/2) rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReductionWithWrittenDivisors, rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

end OSR.Rubi
