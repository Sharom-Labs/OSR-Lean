module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules001To017OfTwoPowersOfSinOrCos
import OSR.FractionalPower.Semantics
import OSR.Rubi.Chapter04.Section04_07_04.Lemmas
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option maxHeartbeats 850000

theorem rubi04_07_04Rule001TwoSinsClosedForm_holds_real_integer_exponents : rubi04_07_04Rule001TwoSinsClosedForm.Holds .real := by
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real rubi04_07_04Rule001TwoSinsClosedForm.body rubi04_07_04Rule001TwoSinsClosedForm.result
  intro env guards t _
  have g := guards _ (show rubi04_07_04Rule001TwoSinsClosedForm.conditions[0]! ∈ rubi04_07_04Rule001TwoSinsClosedForm.conditions by simp [rubi04_07_04Rule001TwoSinsClosedForm])
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  norm_num [rubi04_07_04Rule001TwoSinsClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [rubi04_07_04Rule001TwoSinsClosedForm, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Real.cos_sub]
  rw [Real.cos_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

theorem rubi04_07_04Rule002TwoCossClosedForm_holds_real_integer_exponents : rubi04_07_04Rule002TwoCossClosedForm.Holds .real := by
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real rubi04_07_04Rule002TwoCossClosedForm.body rubi04_07_04Rule002TwoCossClosedForm.result
  intro env guards t _
  have g := guards _ (show rubi04_07_04Rule002TwoCossClosedForm.conditions[0]! ∈ rubi04_07_04Rule002TwoCossClosedForm.conditions by simp [rubi04_07_04Rule002TwoCossClosedForm])
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  norm_num [rubi04_07_04Rule002TwoCossClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [rubi04_07_04Rule002TwoCossClosedForm, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Real.cos_sub]
  rw [Real.cos_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

theorem rubi04_07_04Rule003SinTimesCosClosedForm_holds_real_integer_exponents : rubi04_07_04Rule003SinTimesCosClosedForm.Holds .real := by
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real rubi04_07_04Rule003SinTimesCosClosedForm.body rubi04_07_04Rule003SinTimesCosClosedForm.result
  intro env guards t _
  have g := guards _ (show rubi04_07_04Rule003SinTimesCosClosedForm.conditions[0]! ∈ rubi04_07_04Rule003SinTimesCosClosedForm.conditions by simp [rubi04_07_04Rule003SinTimesCosClosedForm])
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  norm_num [rubi04_07_04Rule003SinTimesCosClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [rubi04_07_04Rule003SinTimesCosClosedForm, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Real.sin_sub]
  rw [Real.sin_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

theorem rubi04_07_04Rule001TwoSinsClosedForm_holds_complex_integer_exponents : rubi04_07_04Rule001TwoSinsClosedForm.Holds .complex := by
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.complex rubi04_07_04Rule001TwoSinsClosedForm.body rubi04_07_04Rule001TwoSinsClosedForm.result
  intro env guards t _
  have g := guards _ (show rubi04_07_04Rule001TwoSinsClosedForm.conditions[0]! ∈ rubi04_07_04Rule001TwoSinsClosedForm.conditions by simp [rubi04_07_04Rule001TwoSinsClosedForm])
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  norm_num [rubi04_07_04Rule001TwoSinsClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [rubi04_07_04Rule001TwoSinsClosedForm, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.complex, FieldInterpretation.complex,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Complex.cos_sub]
  rw [Complex.cos_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

theorem rubi04_07_04Rule002TwoCossClosedForm_holds_complex_integer_exponents : rubi04_07_04Rule002TwoCossClosedForm.Holds .complex := by
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.complex rubi04_07_04Rule002TwoCossClosedForm.body rubi04_07_04Rule002TwoCossClosedForm.result
  intro env guards t _
  have g := guards _ (show rubi04_07_04Rule002TwoCossClosedForm.conditions[0]! ∈ rubi04_07_04Rule002TwoCossClosedForm.conditions by simp [rubi04_07_04Rule002TwoCossClosedForm])
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  norm_num [rubi04_07_04Rule002TwoCossClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [rubi04_07_04Rule002TwoCossClosedForm, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.complex, FieldInterpretation.complex,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Complex.cos_sub]
  rw [Complex.cos_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

theorem rubi04_07_04Rule003SinTimesCosClosedForm_holds_complex_integer_exponents : rubi04_07_04Rule003SinTimesCosClosedForm.Holds .complex := by
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.complex rubi04_07_04Rule003SinTimesCosClosedForm.body rubi04_07_04Rule003SinTimesCosClosedForm.result
  intro env guards t _
  have g := guards _ (show rubi04_07_04Rule003SinTimesCosClosedForm.conditions[0]! ∈ rubi04_07_04Rule003SinTimesCosClosedForm.conditions by simp [rubi04_07_04Rule003SinTimesCosClosedForm])
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  norm_num [rubi04_07_04Rule003SinTimesCosClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, i2] at g
  have hp : env "b" + env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" - env "d") * hz
  have hm : env "b" + -env "d" ≠ 0 := by
    intro hz
    apply g
    linear_combination (env "b" + env "d") * hz
  have minusAngle :
      env "a" + -env "c" + (env "b" + -env "d") * t =
      (env "a" + env "b" * t) - (env "c" + env "d" * t) := by ring
  have plusAngle :
      env "a" + env "c" + (env "b" + env "d") * t =
      (env "a" + env "b" * t) + (env "c" + env "d" * t) := by ring
  norm_num [rubi04_07_04Rule003SinTimesCosClosedForm, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.complex, FieldInterpretation.complex,
    i2, im, im2, hp, hm, minusAngle, plusAngle, Complex.sin_sub]
  rw [Complex.sin_add (env "a" + env "b" * t) (env "c" + env "d" * t)]
  field_simp [hm, hp]
  ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

def rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment (s : String) : ℝ := if s = "b" then 1 else if s = "d" then 2 else 0

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion_holds_real_integer_exponents : rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.Holds .real := by
  intro env guards t source
  have h1 := guards _ (show rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.conditions[0]! ∈ rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.conditions by simp [rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion])
  have h2 := guards _ (show rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.conditions[1]! ∈ rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.conditions by simp [rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion])
  norm_num [rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at h1 h2
  have ang := Section04_07_04.linear_eq_two_mul_linear (t:=t) h2.1 h1 h2.2
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion, Defined, eval, FieldInterpretation.real] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.integrals[0]! ∈ rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.integrals by simp [rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion])
    have d2 := hΦ _ (show rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.integrals[1]! ∈ rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion.integrals by simp [rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion,Defined,eval,FieldInterpretation.real]
    · norm_num [rubi04_07_04Rule004CosSquaredTimesSinPowerExpansion,eval,FieldInterpretation.real,assignmentWithIntegralValues] at d1 d2 ⊢
      have doubled : Real.cos (env "c" + env "d"*t) = 2*(Real.cos (env "a" + env "b"*t))^2-1 := by rw [ang,Real.cos_two_mul]
      rw [doubled] at d2
      convert (d1.const_mul (1/2)).add (d2.const_mul (1/2)) using 1
      ring

theorem rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion_holds_real_integer_exponents : rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.Holds .real := by
  intro env guards t source
  have h1 := guards _ (show rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.conditions[0]! ∈ rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.conditions by simp [rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion])
  have h2 := guards _ (show rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.conditions[1]! ∈ rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.conditions by simp [rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion])
  norm_num [rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at h1 h2
  have ang := Section04_07_04.linear_eq_two_mul_linear (t:=t) h2.1 h1 h2.2
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion, Defined, eval, FieldInterpretation.real] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.integrals[0]! ∈ rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.integrals by simp [rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion])
    have d2 := hΦ _ (show rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.integrals[1]! ∈ rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion.integrals by simp [rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion,Defined,eval,FieldInterpretation.real]
    · norm_num [rubi04_07_04Rule005SinSquaredTimesSinPowerExpansion,eval,FieldInterpretation.real,assignmentWithIntegralValues] at d1 d2 ⊢
      have doubled : Real.cos (env "c" + env "d"*t) = 2*(Real.cos (env "a" + env "b"*t))^2-1 := by rw [ang,Real.cos_two_mul]
      rw [doubled] at d2
      have eq := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
      convert (d1.const_mul (1/2)).add ((d2.const_mul (1/2)).neg) using 1
      all_goals first
        | (solve | ring)
        | cases hp : intValue? (env "p") with
          | none => simp [hp] <;> ring
          | some p =>
            try simp only [hp]
            linear_combination (env "g" * Real.sin (env "c" + env "d" * t)) ^ p * eq

end

end OSR.Rubi
