module

public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules001To053
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.MiscellaneousTrigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_07_04.Lemmas
import OSR.Rubi.Chapter04.Section04_07_04.Lemmas.DoubleAngle
import OSR.Toolkit.BranchCutOpenMap
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section06_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_01_06.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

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

theorem Section04_07_04.not_cos_add_sin_add_one_pos_at_fiveQuartersPi : ¬ 0 < Real.cos Toolkit.fiveQuartersPi + Real.sin Toolkit.fiveQuartersPi + 1 := by
  rw [Toolkit.fiveQuartersPi, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [Real.sqrt_nonneg (2:ℝ)]

theorem Section04_07_04.eventually_sin_two_mul_pos_near_fiveQuartersPi : ∀ᶠ w in 𝓝 Toolkit.fiveQuartersPi, 0 < Real.sin (2*w) :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.eventually
    (lt_mem_nhds (show (0:ℝ) < Real.sin (2 * Toolkit.fiveQuartersPi) by rw [Toolkit.sin_two_mul_fiveQuartersPi]; norm_num))

/-- counterexample: At x=5π/4 the input has sin(2x)=1 and is defined on a neighbourhood, while the logarithm in the proposed primitive has negative argument 1−√2. Every parameter environment satisfying the original guards reaches the same phase. -/
theorem rubi04_07_04Rule024CosOverSqrtSinClosedForm_not_holds_real_integer_exponents : ¬ rubi04_07_04Rule024CosOverSqrtSinClosedForm.Holds .real := by
  apply not_antiderivativeHoldsUnderConditions_of_result_not_defined rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment Toolkit.fiveQuartersPi
  · intro c hc
    simp only [rubi04_07_04Rule024CosOverSqrtSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.real]
  · filter_upwards [Section04_07_04.eventually_sin_two_mul_pos_near_fiveQuartersPi] with w hw
    norm_num [rubi04_07_04Rule024CosOverSqrtSinClosedForm, Defined, eval, rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment, FieldInterpretation.real, hw.le, hw, Real.sqrt_ne_zero'.2 hw]
  · norm_num [rubi04_07_04Rule024CosOverSqrtSinClosedForm, Defined, eval, rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment, FieldInterpretation.real, Toolkit.sin_two_mul_fiveQuartersPi, Section04_07_04.not_cos_add_sin_add_one_pos_at_fiveQuartersPi]

/-- counterexample: At x=5π/4 the input has sin(2x)=1 and is defined on a neighbourhood, while the logarithm in the proposed primitive has negative argument 1−√2. Every parameter environment satisfying the original guards reaches the same phase. -/
theorem rubi04_07_04Rule025SinOverSqrtSinClosedForm_not_holds_real_integer_exponents : ¬ rubi04_07_04Rule025SinOverSqrtSinClosedForm.Holds .real := by
  apply not_antiderivativeHoldsUnderConditions_of_result_not_defined rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment Toolkit.fiveQuartersPi
  · intro c hc
    simp only [rubi04_07_04Rule025SinOverSqrtSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num [rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.real]
  · filter_upwards [Section04_07_04.eventually_sin_two_mul_pos_near_fiveQuartersPi] with w hw
    norm_num [rubi04_07_04Rule025SinOverSqrtSinClosedForm, Defined, eval, rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment, FieldInterpretation.real, hw.le, hw, Real.sqrt_ne_zero'.2 hw]
  · norm_num [rubi04_07_04Rule025SinOverSqrtSinClosedForm, Defined, eval, rubi04_07_04Rule001TwoSinsClosedForm.sharedSampleAssignment, FieldInterpretation.real, Toolkit.sin_two_mul_fiveQuartersPi, Section04_07_04.not_cos_add_sin_add_one_pos_at_fiveQuartersPi]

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

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_04Rule006CosPowerTimesSinPowerRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.pow (.pow (.var "e") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2),
    .int (.var "p"),
    .ne (.pow (.var "e") (.var "p")) (.int 0)]
  priority := 12912
  description := "RUBI 4.7.4 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:6" "4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n.m#6"

/-- integration.rubi04_07_04Rule007TwoSinPowersRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.pow (.pow (.var "f") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")) (.pow (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.var "p")))))]
  independent := ["a", "b", "c", "d", "f", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2),
    .int (.var "p"),
    .ne (.pow (.var "f") (.var "p")) (.int 0)]
  priority := 12681
  description := "RUBI 4.7.4 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:7" "4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n.m#7"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_real_integer_exponents : rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.conditions rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.body
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.result rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" * env "c" - env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hdb : env "d" * (env "b")⁻¹ = 2 := by
    have h := hc (.eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2))
      (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h
    exact h.2
  have hb : env "b" ≠ 0 := by
    intro h0; rw [h0, inv_zero, mul_zero] at hdb; norm_num at hdb
  have hd : env "d" = 2 * env "b" := by field_simp at hdb; linear_combination hdb
  have hcc : env "c" = 2 * env "a" := by
    have : env "b" * (env "c" - 2 * env "a") = 0 := by rw [hd] at hrel; linear_combination hrel
    linear_combination (mul_eq_zero.mp this).resolve_left hb
  have hZ : ∀ w, Real.sin (env "c" + env "d" * w) = 2 * Real.sin (env "a" + env "b" * w) *
      Real.cos (env "a" + env "b" * w) := by
    intro w
    rw [show env "c" + env "d" * w = 2 * (env "a" + env "b" * w) by rw [hcc, hd]; ring,
        Real.sin_two_mul]
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hW0 : (l < 0 → env "e" ≠ 0) ∧ env "e" ^ l ≠ 0 := by
    have h := hc (.ne (.pow (.var "e") (.var "p")) (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] at h
    tauto
  obtain ⟨hle, hel⟩ := hW0
  have emp : intValue? (env "m" + env "p") = some (m + l) :=
    (intValue?_eq_some_iff _ _).2 (by
      rw [(intValue?_eq_some_iff _ _).1 hkm, (intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.body →
      (m < 0 → env "e" * Real.cos (env "a" + env "b" * w) ≠ 0) ∧
      (l < 0 → Real.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hCw, hZw⟩ := hD w hw
    have hc0 : l < 0 → Real.cos (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have hs0 : l < 0 → Real.sin (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have goal : (m + l < 0 → env "e" * Real.cos (env "a" + env "b" * w) ≠ 0) ∧
        (l < 0 → Real.sin (env "a" + env "b" * w) ≠ 0) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases (show m < 0 ∨ l < 0 by omega) with h1 | h1
        · exact hCw h1
        · exact mul_ne_zero (hle h1) (hc0 h1)
      · exact hs0 h
    simp only [ne_eq, mul_eq_zero, not_or] at goal
    simp [Defined, eval, FieldInterpretation.real, hkp, emp]
    tauto
  · filter_upwards with w
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp] at *
    tauto
  · simp only [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * Real.cos (env "a" + env "b" * t)) ^ (m + l) *
        (Real.sin (env "a" + env "b" * t)) ^ l) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkp, emp]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.result) = fun w => (2 : ℝ) ^ l * (env "e" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.body =
        (env "e" * Real.cos (env "a" + env "b" * t)) ^ m *
        (Real.sin (env "c" + env "d" * t)) ^ l := by
      simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, eval, FieldInterpretation.real, hkm, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    obtain ⟨hC0, hZ0⟩ := hD t hF.self_of_nhds
    have hc0t : l < 0 → Real.cos (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have hs0t : l < 0 → Real.sin (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have eC : (env "e" * Real.cos (env "a" + env "b" * t)) ^ (m + l) =
        (env "e" * Real.cos (env "a" + env "b" * t)) ^ m *
        (env "e" * Real.cos (env "a" + env "b" * t)) ^ l := by
      apply zpow_add'
      by_cases h0 : env "e" * Real.cos (env "a" + env "b" * t) = 0
      · right
        have hm : ¬ m < 0 := fun hm => hC0 hm h0
        have hl : ¬ l < 0 := fun hl => by
          have := hc0t hl
          exact this (by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h (hle hl)
            · exact h)
        omega
      · left; exact h0
    rw [eC, hZ t]
    simp only [mul_zpow]
    field_simp

theorem rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.conditions rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.body
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.result rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" * env "c" - env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hdb : env "d" * (env "b")⁻¹ = 2 := by
    have h := hc (.eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2))
      (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h
    exact h.2
  have hb : env "b" ≠ 0 := by
    intro h0; rw [h0, inv_zero, mul_zero] at hdb; norm_num at hdb
  have hd : env "d" = 2 * env "b" := by field_simp at hdb; linear_combination hdb
  have hcc : env "c" = 2 * env "a" := by
    have : env "b" * (env "c" - 2 * env "a") = 0 := by rw [hd] at hrel; linear_combination hrel
    linear_combination (mul_eq_zero.mp this).resolve_left hb
  have hZ : ∀ w, Complex.sin (env "c" + env "d" * w) = 2 * Complex.sin (env "a" + env "b" * w) *
      Complex.cos (env "a" + env "b" * w) := by
    intro w
    rw [show env "c" + env "d" * w = 2 * (env "a" + env "b" * w) by rw [hcc, hd]; ring,
        Complex.sin_two_mul]
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkp] at h
  have hW0 : (l < 0 → env "e" ≠ 0) ∧ env "e" ^ l ≠ 0 := by
    have h := hc (.ne (.pow (.var "e") (.var "p")) (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] at h
    tauto
  obtain ⟨hle, hel⟩ := hW0
  have emp : intValue? (env "m" + env "p") = some (m + l) :=
    (intValue?_eq_some_iff _ _).2 (by
      rw [(intValue?_eq_some_iff _ _).1 hkm, (intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.body →
      (m < 0 → env "e" * Complex.cos (env "a" + env "b" * w) ≠ 0) ∧
      (l < 0 → Complex.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkp] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hCw, hZw⟩ := hD w hw
    have hc0 : l < 0 → Complex.cos (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have hs0 : l < 0 → Complex.sin (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have goal : (m + l < 0 → env "e" * Complex.cos (env "a" + env "b" * w) ≠ 0) ∧
        (l < 0 → Complex.sin (env "a" + env "b" * w) ≠ 0) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases (show m < 0 ∨ l < 0 by omega) with h1 | h1
        · exact hCw h1
        · exact mul_ne_zero (hle h1) (hc0 h1)
      · exact hs0 h
    simp only [ne_eq, mul_eq_zero, not_or] at goal
    simp [Defined, eval, FieldInterpretation.complex, hkp, emp]
    tauto
  · filter_upwards with w
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp] at *
    tauto
  · simp only [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * Complex.cos (env "a" + env "b" * t)) ^ (m + l) *
        (Complex.sin (env "a" + env "b" * t)) ^ l) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkp, emp]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.result) = fun w => (2 : ℂ) ^ l * (env "e" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.body =
        (env "e" * Complex.cos (env "a" + env "b" * t)) ^ m *
        (Complex.sin (env "c" + env "d" * t)) ^ l := by
      simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, eval, FieldInterpretation.complex, hkm, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    obtain ⟨hC0, hZ0⟩ := hD t hF.self_of_nhds
    have hc0t : l < 0 → Complex.cos (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have hs0t : l < 0 → Complex.sin (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have eC : (env "e" * Complex.cos (env "a" + env "b" * t)) ^ (m + l) =
        (env "e" * Complex.cos (env "a" + env "b" * t)) ^ m *
        (env "e" * Complex.cos (env "a" + env "b" * t)) ^ l := by
      apply zpow_add'
      by_cases h0 : env "e" * Complex.cos (env "a" + env "b" * t) = 0
      · right
        have hm : ¬ m < 0 := fun hm => hC0 hm h0
        have hl : ¬ l < 0 := fun hl => by
          have := hc0t hl
          exact this (by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h (hle hl)
            · exact h)
        omega
      · left; exact h0
    rw [eC, hZ t]
    simp only [mul_zpow]
    field_simp

theorem rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_real_integer_exponents : rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.conditions rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.body
    rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.result rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" * env "c" - env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hdb : env "d" * (env "b")⁻¹ = 2 := by
    have h := hc (.eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2))
      (by simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h
    exact h.2
  have hb : env "b" ≠ 0 := by
    intro h0; rw [h0, inv_zero, mul_zero] at hdb; norm_num at hdb
  have hd : env "d" = 2 * env "b" := by field_simp at hdb; linear_combination hdb
  have hcc : env "c" = 2 * env "a" := by
    have : env "b" * (env "c" - 2 * env "a") = 0 := by rw [hd] at hrel; linear_combination hrel
    linear_combination (mul_eq_zero.mp this).resolve_left hb
  have hZ : ∀ w, Real.sin (env "c" + env "d" * w) = 2 * Real.sin (env "a" + env "b" * w) *
      Real.cos (env "a" + env "b" * w) := by
    intro w
    rw [show env "c" + env "d" * w = 2 * (env "a" + env "b" * w) by rw [hcc, hd]; ring,
        Real.sin_two_mul]
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkp] at h
  have hW0 : (l < 0 → env "f" ≠ 0) ∧ env "f" ^ l ≠ 0 := by
    have h := hc (.ne (.pow (.var "f") (.var "p")) (.int 0)) (by simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] at h
    tauto
  obtain ⟨hlf, hfl⟩ := hW0
  have enp : intValue? (env "n" + env "p") = some (k + l) :=
    (intValue?_eq_some_iff _ _).2 (by
      rw [(intValue?_eq_some_iff _ _).1 hkn, (intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.body →
      (k < 0 → env "f" * Real.sin (env "a" + env "b" * w) ≠ 0) ∧
      (l < 0 → Real.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkp] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hSw, hZw⟩ := hD w hw
    have hc0 : l < 0 → Real.cos (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have hs0 : l < 0 → Real.sin (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have goal : (l < 0 → Real.cos (env "a" + env "b" * w) ≠ 0) ∧
        (k + l < 0 → env "f" * Real.sin (env "a" + env "b" * w) ≠ 0) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact hc0 h
      · rcases (show k < 0 ∨ l < 0 by omega) with h1 | h1
        · exact hSw h1
        · exact mul_ne_zero (hlf h1) (hs0 h1)
    simp only [ne_eq, mul_eq_zero, not_or] at goal
    simp [Defined, eval, FieldInterpretation.real, hkp, enp]
    tauto
  · filter_upwards with w
    simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp] at *
    tauto
  · simp only [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((Real.cos (env "a" + env "b" * t)) ^ l *
        (env "f" * Real.sin (env "a" + env "b" * t)) ^ (k + l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkp, enp]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.result) = fun w => (2 : ℝ) ^ l * (env "f" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.body =
        (env "f" * Real.sin (env "a" + env "b" * t)) ^ k *
        (Real.sin (env "c" + env "d" * t)) ^ l := by
      simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, eval, FieldInterpretation.real, hkn, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    obtain ⟨hS0, hZ0⟩ := hD t hF.self_of_nhds
    have hc0t : l < 0 → Real.cos (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have hs0t : l < 0 → Real.sin (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have eS : (env "f" * Real.sin (env "a" + env "b" * t)) ^ (k + l) =
        (env "f" * Real.sin (env "a" + env "b" * t)) ^ k *
        (env "f" * Real.sin (env "a" + env "b" * t)) ^ l := by
      apply zpow_add'
      by_cases h0 : env "f" * Real.sin (env "a" + env "b" * t) = 0
      · right
        have hm : ¬ k < 0 := fun hm => hS0 hm h0
        have hl : ¬ l < 0 := fun hl => by
          have := hs0t hl
          exact this (by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h (hlf hl)
            · exact h)
        omega
      · left; exact h0
    rw [eS, hZ t]
    simp only [mul_zpow]
    field_simp

theorem rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.conditions rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.body
    rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.result rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" * env "c" - env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hdb : env "d" * (env "b")⁻¹ = 2 := by
    have h := hc (.eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2))
      (by simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h
    exact h.2
  have hb : env "b" ≠ 0 := by
    intro h0; rw [h0, inv_zero, mul_zero] at hdb; norm_num at hdb
  have hd : env "d" = 2 * env "b" := by field_simp at hdb; linear_combination hdb
  have hcc : env "c" = 2 * env "a" := by
    have : env "b" * (env "c" - 2 * env "a") = 0 := by rw [hd] at hrel; linear_combination hrel
    linear_combination (mul_eq_zero.mp this).resolve_left hb
  have hZ : ∀ w, Complex.sin (env "c" + env "d" * w) = 2 * Complex.sin (env "a" + env "b" * w) *
      Complex.cos (env "a" + env "b" * w) := by
    intro w
    rw [show env "c" + env "d" * w = 2 * (env "a" + env "b" * w) by rw [hcc, hd]; ring,
        Complex.sin_two_mul]
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hkp] at h
  have hW0 : (l < 0 → env "f" ≠ 0) ∧ env "f" ^ l ≠ 0 := by
    have h := hc (.ne (.pow (.var "f") (.var "p")) (.int 0)) (by simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] at h
    tauto
  obtain ⟨hlf, hfl⟩ := hW0
  have enp : intValue? (env "n" + env "p") = some (k + l) :=
    (intValue?_eq_some_iff _ _).2 (by
      rw [(intValue?_eq_some_iff _ _).1 hkn, (intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.body →
      (k < 0 → env "f" * Complex.sin (env "a" + env "b" * w) ≠ 0) ∧
      (l < 0 → Complex.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hkp] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hSw, hZw⟩ := hD w hw
    have hc0 : l < 0 → Complex.cos (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have hs0 : l < 0 → Complex.sin (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have goal : (l < 0 → Complex.cos (env "a" + env "b" * w) ≠ 0) ∧
        (k + l < 0 → env "f" * Complex.sin (env "a" + env "b" * w) ≠ 0) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact hc0 h
      · rcases (show k < 0 ∨ l < 0 by omega) with h1 | h1
        · exact hSw h1
        · exact mul_ne_zero (hlf h1) (hs0 h1)
    simp only [ne_eq, mul_eq_zero, not_or] at goal
    simp [Defined, eval, FieldInterpretation.complex, hkp, enp]
    tauto
  · filter_upwards with w
    simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp] at *
    tauto
  · simp only [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((Complex.cos (env "a" + env "b" * t)) ^ l *
        (env "f" * Complex.sin (env "a" + env "b" * t)) ^ (k + l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkp, enp]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.result) = fun w => (2 : ℂ) ^ l * (env "f" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.body =
        (env "f" * Complex.sin (env "a" + env "b" * t)) ^ k *
        (Complex.sin (env "c" + env "d" * t)) ^ l := by
      simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, eval, FieldInterpretation.complex, hkn, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    obtain ⟨hS0, hZ0⟩ := hD t hF.self_of_nhds
    have hc0t : l < 0 → Complex.cos (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have hs0t : l < 0 → Complex.sin (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have eS : (env "f" * Complex.sin (env "a" + env "b" * t)) ^ (k + l) =
        (env "f" * Complex.sin (env "a" + env "b" * t)) ^ k *
        (env "f" * Complex.sin (env "a" + env "b" * t)) ^ l := by
      apply zpow_add'
      by_cases h0 : env "f" * Complex.sin (env "a" + env "b" * t) = 0
      · right
        have hm : ¬ k < 0 := fun hm => hS0 hm h0
        have hl : ¬ l < 0 := fun hl => by
          have := hs0t hl
          exact this (by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h (hlf hl)
            · exact h)
        omega
      · left; exact h0
    rw [eS, hZ t]
    simp only [mul_zpow]
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.7.4 #10: the derivative of the stated result. -/
theorem rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm_holds_real : rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.conditions
    rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.body rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.result
  intro env hcs t hF
  simp [rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_defined_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hc, ⟨hb, hd⟩, hp, hm⟩ := hcs
  have b0 := Toolkit.base_ne_zero_of_neg_one_power id hb
  obtain rfl : d = 2 * b := by
    field_simp at hd
    linarith
  obtain rfl : c = 2 * a := by
    have h : b * (c - 2 * a) = 0 := by linear_combination hc
    linarith [(mul_eq_zero.1 h).resolve_left b0]
  have hV : ∀ᶠ x in 𝓝 t, 0 < g * Real.sin (2 * a + 2 * b * x) := by
    filter_upwards [h2] with x h
    rcases h with h | ⟨-, k, hk⟩
    · exact h
    · exact absurd ((FieldInterpretation.real.toInt?_eq _ _).2 hk) (hp k)
  have v0 := hV.self_of_nhds
  have g0 : g ≠ 0 := left_ne_zero_of_mul v0.ne'
  have m0 : m ≠ 0 := by
    rintro rfl
    exact hp (-1) ((FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; linarith))
  have hu := h1.self_of_nhds
  have u0 : e * Real.cos (a + b * t) ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have f0 := right_ne_zero_of_mul u0
  have e0 := left_ne_zero_of_mul u0
  have l1 : HasDerivAt (fun v => a + b * v) b t :=
    (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (mul_one b)
  have l2 : HasDerivAt (fun v => 2 * a + 2 * b * v) (2 * b) t :=
    (((hasDerivAt_id t).const_mul (2 * b)).const_add (2 * a)).congr_deriv (mul_one _)
  have d1 := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun v => e * Real.cos (a + b * v)) hu
    (l1.cos.const_mul e)
  have d2 := PowerDerivativeLaws.real.hasDerivAt_comp_div
    (f := fun v => g * Real.sin (2 * a + 2 * b * v)) (p := p + 1) (Or.inl v0) (l2.sin.const_mul g)
  refine ⟨⟨⟨h1, hV.mono fun x h => Or.inl h⟩, Or.inl ⟨⟨b0, g0⟩, m0⟩⟩, ?_⟩
  refine ((d1.fun_mul d2).mul_const _).fun_neg.congr_deriv ?_
  rw [PowerDerivativeLaws.real.pow_add_one p v0.ne']
  have hp' : p + 1 = -m / 2 := by linarith
  have hs : Real.sin (2 * a + 2 * b * t) = 2 * Real.sin (a + b * t) * Real.cos (a + b * t) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have hk : Real.cos (2 * a + 2 * b * t) = Real.cos (a + b * t) ^ 2 - Real.sin (a + b * t) ^ 2 := by
    rw [← Real.cos_two_mul']
    ring_nf
  have h1 := Real.sin_sq_add_cos_sq (a + b * t)
  rw [hp']
  change -((_ * PowerExtension.real.pow (e * Real.cos (a + b * t)) m * _ / _ * _ + _) * _) =
    PowerExtension.real.pow (e * Real.cos (a + b * t)) m *
      PowerExtension.real.pow (g * Real.sin (2 * a + 2 * b * t)) p
  have hw := right_ne_zero_of_mul v0.ne'
  generalize PowerExtension.real.pow (e * Real.cos (a + b * t)) m = A
  generalize PowerExtension.real.pow (g * Real.sin (2 * a + 2 * b * t)) p = B
  rw [hs] at hw
  rw [hs, hk]
  have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have c0 := right_ne_zero_of_mul hw
  generalize Real.sin (a + b * t) = s at *
  generalize Real.cos (a + b * t) = k at *
  field_simp
  linear_combination A * B * h1

/-- 4.7.4 #11: the derivative of the stated result. -/
theorem rubi04_07_04Rule011TwoSinPowersClosedForm_holds_real : rubi04_07_04Rule011TwoSinPowersClosedForm.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_07_04Rule011TwoSinPowersClosedForm.conditions
    rubi04_07_04Rule011TwoSinPowersClosedForm.body rubi04_07_04Rule011TwoSinPowersClosedForm.result
  intro env hcs t hF
  simp [rubi04_07_04Rule011TwoSinPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_defined_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hc, ⟨hb, hd⟩, hp, hm⟩ := hcs
  have b0 := Toolkit.base_ne_zero_of_neg_one_power id hb
  obtain rfl : d = 2 * b := by
    field_simp at hd
    linarith
  obtain rfl : c = 2 * a := by
    have h : b * (c - 2 * a) = 0 := by linear_combination hc
    linarith [(mul_eq_zero.1 h).resolve_left b0]
  have hV : ∀ᶠ x in 𝓝 t, 0 < g * Real.sin (2 * a + 2 * b * x) := by
    filter_upwards [h2] with x h
    rcases h with h | ⟨-, k, hk⟩
    · exact h
    · exact absurd ((FieldInterpretation.real.toInt?_eq _ _).2 hk) (hp k)
  have v0 := hV.self_of_nhds
  have g0 : g ≠ 0 := left_ne_zero_of_mul v0.ne'
  have m0 : m ≠ 0 := by
    rintro rfl
    exact hp (-1) ((FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; linarith))
  have hu := h1.self_of_nhds
  have u0 : e * Real.sin (a + b * t) ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have f0 := right_ne_zero_of_mul u0
  have e0 := left_ne_zero_of_mul u0
  have l1 : HasDerivAt (fun v => a + b * v) b t :=
    (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (mul_one b)
  have l2 : HasDerivAt (fun v => 2 * a + 2 * b * v) (2 * b) t :=
    (((hasDerivAt_id t).const_mul (2 * b)).const_add (2 * a)).congr_deriv (mul_one _)
  have d1 := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun v => e * Real.sin (a + b * v)) hu
    (l1.sin.const_mul e)
  have d2 := PowerDerivativeLaws.real.hasDerivAt_comp_div
    (f := fun v => g * Real.sin (2 * a + 2 * b * v)) (p := p + 1) (Or.inl v0) (l2.sin.const_mul g)
  refine ⟨⟨⟨h1, hV.mono fun x h => Or.inl h⟩, Or.inl ⟨⟨b0, g0⟩, m0⟩⟩, ?_⟩
  refine ((d1.fun_mul d2).mul_const _).congr_deriv ?_
  rw [PowerDerivativeLaws.real.pow_add_one p v0.ne']
  have hp' : p + 1 = -m / 2 := by linarith
  have hs : Real.sin (2 * a + 2 * b * t) = 2 * Real.sin (a + b * t) * Real.cos (a + b * t) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have hk : Real.cos (2 * a + 2 * b * t) = Real.cos (a + b * t) ^ 2 - Real.sin (a + b * t) ^ 2 := by
    rw [← Real.cos_two_mul']
    ring_nf
  have h1 := Real.sin_sq_add_cos_sq (a + b * t)
  rw [hp']
  change (_ * PowerExtension.real.pow (e * Real.sin (a + b * t)) m * _ / _ * _ + _) * _ =
    PowerExtension.real.pow (e * Real.sin (a + b * t)) m *
      PowerExtension.real.pow (g * Real.sin (2 * a + 2 * b * t)) p
  have hw := right_ne_zero_of_mul v0.ne'
  generalize PowerExtension.real.pow (e * Real.sin (a + b * t)) m = A
  generalize PowerExtension.real.pow (g * Real.sin (2 * a + 2 * b * t)) p = B
  rw [hs] at hw
  rw [hs, hk]
  have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have c0 := right_ne_zero_of_mul hw
  generalize Real.sin (a + b * t) = s at *
  generalize Real.cos (a + b * t) = k at *
  field_simp
  linear_combination A * B * h1

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.4 #6: a double angle, with an integer power of `sin (c + d x)`. -/
theorem rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.conditions
      rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.body rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.result
      rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, ⟨k, hk⟩, he, hep⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hd : d = 2 * b := by
    field_simp at he2
    linear_combination he2
  subst hd
  have hc : c = 2 * a := mul_left_cancel₀ hn1 (by linear_combination he1)
  subst hc
  have hs (x : 𝕜) : I.sin (2 * a + 2 * b * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) :=
    (fc.double _ (a + b * x) (by ring)).2
  simp only [hs] at hb2 ⊢
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * x)) k :=
    hb2.mono fun x h => K.int_defined _ k (by have := K.ne_zero _ _ h; grind)
  refine ⟨⟨hb1.mono fun x h => K.shift_defined _ _ k h, hd1⟩, fun Φ h1 =>
    ⟨⟨K.int_defined _ _ two_ne_zero, he, Or.inl hep⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_int _ _ _ hb10]
  simp only [K.pow_int, mul_zpow] at *
  field_simp

theorem rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_real : rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_complex : rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.7.4 #7: a double angle, with an integer power of `sin (c + d x)`. -/
theorem rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.conditions
      rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.body rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.result
      rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, ⟨k, hk⟩, he, hep⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hd : d = 2 * b := by
    field_simp at he2
    linear_combination he2
  subst hd
  have hc : c = 2 * a := mul_left_cancel₀ hn1 (by linear_combination he1)
  subst hc
  have hs (x : 𝕜) : I.sin (2 * a + 2 * b * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) :=
    (fc.double _ (a + b * x) (by ring)).2
  simp only [hs] at hb2 ⊢
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * x)) k :=
    hb2.mono fun x h => K.int_defined _ k (by have := K.ne_zero _ _ h; grind)
  refine ⟨⟨hd1, hb1.mono fun x h => K.shift_defined _ _ k h⟩, fun Φ h1 =>
    ⟨⟨K.int_defined _ _ two_ne_zero, he, Or.inl hep⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_int _ _ _ hb10]
  simp only [K.pow_int, mul_zpow] at *
  field_simp

theorem rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_real : rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_complex : rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.4 #12: lowering `m` by 4 and raising `p` by 2. -/
theorem rubi04_07_04Rule012CosPowerTimesSinPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule012CosPowerTimesSinPowerReduction.conditions
      rubi04_07_04Rule012CosPowerTimesSinPowerReduction.body rubi04_07_04Rule012CosPowerTimesSinPowerReduction.result
      rubi04_07_04Rule012CosPowerTimesSinPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule012CosPowerTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hl2, -, hi1, hi2⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord2.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => g * I.sin (c + d * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + (-2)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e * I.cos (a + b * t)) (m + (-4)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (g * I.sin (c + d * t)) (p + 2) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.cos (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (e * I.cos (a + b * t)) (m + (-4)) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W3 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 2) = W4 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W5 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule012CosPowerTimesSinPowerReduction_holds_real : rubi04_07_04Rule012CosPowerTimesSinPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule012CosPowerTimesSinPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi04_07_04Rule012CosPowerTimesSinPowerReduction_holds_complex : rubi04_07_04Rule012CosPowerTimesSinPowerReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule012CosPowerTimesSinPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one
    Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

/-- 4.7.4 #13: lowering `m` by 4 and raising `p` by 2. -/
theorem rubi04_07_04Rule013TwoSinPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule013TwoSinPowersReduction.conditions
      rubi04_07_04Rule013TwoSinPowersReduction.body rubi04_07_04Rule013TwoSinPowersReduction.result
      rubi04_07_04Rule013TwoSinPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule013TwoSinPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hl2, -, hi1, hi2⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord2.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * I.sin (a + b * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => g * I.sin (c + d * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.sin (a + b * t)) (m + (-2)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e * I.sin (a + b * t)) (m + (-4)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (g * I.sin (c + d * t)) (p + 2) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.sin (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (e * I.sin (a + b * t)) (m + (-4)) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W3 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 2) = W4 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W5 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule013TwoSinPowersReduction_holds_real : rubi04_07_04Rule013TwoSinPowersReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule013TwoSinPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi04_07_04Rule013TwoSinPowersReduction_holds_complex : rubi04_07_04Rule013TwoSinPowersReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule013TwoSinPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one
    Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

/-- 4.7.4 #14: lowering `m` by 2 and raising `p` by 2. -/
theorem rubi04_07_04Rule014CosPowerTimesSinPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule014CosPowerTimesSinPowerReduction.conditions
      rubi04_07_04Rule014CosPowerTimesSinPowerReduction.body rubi04_07_04Rule014CosPowerTimesSinPowerReduction.result
      rubi04_07_04Rule014CosPowerTimesSinPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule014CosPowerTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hl2, hn2, -, hi1, hi2⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hd3.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + (-2)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (g * I.sin (c + d * t)) (p + 2) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.cos (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 2) = W3 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W4 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc7 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 2 * p + 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_07_04Rule014CosPowerTimesSinPowerReduction_holds_real : rubi04_07_04Rule014CosPowerTimesSinPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule014CosPowerTimesSinPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule014CosPowerTimesSinPowerReduction_holds_complex : rubi04_07_04Rule014CosPowerTimesSinPowerReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule014CosPowerTimesSinPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #15: lowering `m` by 2 and raising `p` by 2. -/
theorem rubi04_07_04Rule015TwoSinPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule015TwoSinPowersReduction.conditions
      rubi04_07_04Rule015TwoSinPowersReduction.body rubi04_07_04Rule015TwoSinPowersReduction.result
      rubi04_07_04Rule015TwoSinPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule015TwoSinPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hl2, hn2, -, hi1, hi2⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * I.sin (a + b * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hd3.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.sin (a + b * t)) (m + (-2)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (g * I.sin (c + d * t)) (p + 2) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.sin (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 2) = W3 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W4 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc7 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 2 * p + 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_07_04Rule015TwoSinPowersReduction_holds_real : rubi04_07_04Rule015TwoSinPowersReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule015TwoSinPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule015TwoSinPowersReduction_holds_complex : rubi04_07_04Rule015TwoSinPowersReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule015TwoSinPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #16: lowering `m` by 2. -/
theorem rubi04_07_04Rule016CosPowerTimesSinPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule016CosPowerTimesSinPowerReduction.conditions
      rubi04_07_04Rule016CosPowerTimesSinPowerReduction.body rubi04_07_04Rule016CosPowerTimesSinPowerReduction.result
      rubi04_07_04Rule016CosPowerTimesSinPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule016CosPowerTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hn2, hi1, hi2⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => g * I.sin (c + d * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + (-2)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.cos (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W2 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W3 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 2 * p = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule016CosPowerTimesSinPowerReduction_holds_real : rubi04_07_04Rule016CosPowerTimesSinPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule016CosPowerTimesSinPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule016CosPowerTimesSinPowerReduction_holds_complex : rubi04_07_04Rule016CosPowerTimesSinPowerReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule016CosPowerTimesSinPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #17: lowering `m` by 2. -/
theorem rubi04_07_04Rule017TwoSinPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule017TwoSinPowersReduction.conditions
      rubi04_07_04Rule017TwoSinPowersReduction.body rubi04_07_04Rule017TwoSinPowersReduction.result
      rubi04_07_04Rule017TwoSinPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule017TwoSinPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hn2, hi1, hi2⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * I.sin (a + b * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => g * I.sin (c + d * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.sin (a + b * t)) (m + (-2)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.sin (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W2 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W3 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 2 * p = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule017TwoSinPowersReduction_holds_real : rubi04_07_04Rule017TwoSinPowersReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule017TwoSinPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule017TwoSinPowersReduction_holds_complex : rubi04_07_04Rule017TwoSinPowersReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule017TwoSinPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #18: raising `m` by 2. -/
theorem rubi04_07_04Rule018CosPowerTimesSinPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule018CosPowerTimesSinPowerReduction.conditions
      rubi04_07_04Rule018CosPowerTimesSinPowerReduction.body rubi04_07_04Rule018CosPowerTimesSinPowerReduction.result
      rubi04_07_04Rule018CosPowerTimesSinPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule018CosPowerTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hn2, hn3, hi1, hi2⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬e ^ 2 = 0 := by grind
  have hg3 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hd2.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * I.cos (a + b * t)) (m + 2) = P.pow (e * I.cos (a + b * t)) m *
    (e * I.cos (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W1 at *
  generalize P.pow (e * I.cos (a + b * t)) (m + 2) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W3 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 2 * p + 2 = w1 at *
  generalize hw2 : m + p + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_07_04Rule018CosPowerTimesSinPowerReduction_holds_real : rubi04_07_04Rule018CosPowerTimesSinPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule018CosPowerTimesSinPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule018CosPowerTimesSinPowerReduction_holds_complex : rubi04_07_04Rule018CosPowerTimesSinPowerReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule018CosPowerTimesSinPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #19: raising `m` by 2. -/
theorem rubi04_07_04Rule019TwoSinPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule019TwoSinPowersReduction.conditions
      rubi04_07_04Rule019TwoSinPowersReduction.body rubi04_07_04Rule019TwoSinPowersReduction.result
      rubi04_07_04Rule019TwoSinPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule019TwoSinPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hn2, hn3, hi1, hi2⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬e ^ 2 = 0 := by grind
  have hg3 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e * I.sin (a + b * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hd2.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * I.sin (a + b * t)) (m + 2) = P.pow (e * I.sin (a + b * t)) m *
    (e * I.sin (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W1 at *
  generalize P.pow (e * I.sin (a + b * t)) (m + 2) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W3 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_g : g ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : m + 2 * p + 2 = w1 at *
  generalize hw2 : m + p + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_07_04Rule019TwoSinPowersReduction_holds_real : rubi04_07_04Rule019TwoSinPowersReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule019TwoSinPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule019TwoSinPowersReduction_holds_complex : rubi04_07_04Rule019TwoSinPowersReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule019TwoSinPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #20: lowering `p` by 1. -/
theorem rubi04_07_04Rule020CosTimesSinPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (op : PositiveAddOneNonzeroLaws I) (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule020CosTimesSinPowerReduction.conditions
      rubi04_07_04Rule020CosTimesSinPowerReduction.body rubi04_07_04Rule020CosTimesSinPowerReduction.result
      rubi04_07_04Rule020CosTimesSinPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule020CosTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hba := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, ho1, hi1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬2 * p + 1 = 0 := by exact op.odd_ne _ ho1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hd1 h1 hp1
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : 2 * p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule020CosTimesSinPowerReduction_holds_real : rubi04_07_04Rule020CosTimesSinPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule020CosTimesSinPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PositiveAddOneNonzeroLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_04Rule020CosTimesSinPowerReduction_holds_complex : rubi04_07_04Rule020CosTimesSinPowerReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule020CosTimesSinPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PositiveAddOneNonzeroLaws.complex
    TrigAndExpLaws.complex StrictOrderLaws.complex

/-- 4.7.4 #21: lowering `p` by 1. -/
theorem rubi04_07_04Rule021SinTimesSinPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (op : PositiveAddOneNonzeroLaws I) (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule021SinTimesSinPowerReduction.conditions
      rubi04_07_04Rule021SinTimesSinPowerReduction.body rubi04_07_04Rule021SinTimesSinPowerReduction.result
      rubi04_07_04Rule021SinTimesSinPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule021SinTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hba := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, ho1, hi1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬2 * p + 1 = 0 := by exact op.odd_ne _ ho1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hd1 h1 hp1
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : 2 * p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule021SinTimesSinPowerReduction_holds_real : rubi04_07_04Rule021SinTimesSinPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule021SinTimesSinPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PositiveAddOneNonzeroLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_04Rule021SinTimesSinPowerReduction_holds_complex : rubi04_07_04Rule021SinTimesSinPowerReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule021SinTimesSinPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PositiveAddOneNonzeroLaws.complex
    TrigAndExpLaws.complex StrictOrderLaws.complex

/-- 4.7.4 #22: raising `p` by 1. -/
theorem rubi04_07_04Rule022CosTimesSinPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule022CosTimesSinPowerReduction.conditions
      rubi04_07_04Rule022CosTimesSinPowerReduction.body rubi04_07_04Rule022CosTimesSinPowerReduction.result
      rubi04_07_04Rule022CosTimesSinPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule022CosTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hba := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hi1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule022CosTimesSinPowerReduction_holds_real : rubi04_07_04Rule022CosTimesSinPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule022CosTimesSinPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule022CosTimesSinPowerReduction_holds_complex : rubi04_07_04Rule022CosTimesSinPowerReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule022CosTimesSinPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #23: raising `p` by 1. -/
theorem rubi04_07_04Rule023SinTimesSinPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule023SinTimesSinPowerReduction.conditions
      rubi04_07_04Rule023SinTimesSinPowerReduction.body rubi04_07_04Rule023SinTimesSinPowerReduction.result
      rubi04_07_04Rule023SinTimesSinPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule023SinTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hba := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hi1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule023SinTimesSinPowerReduction_holds_real : rubi04_07_04Rule023SinTimesSinPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule023SinTimesSinPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule023SinTimesSinPowerReduction_holds_complex : rubi04_07_04Rule023SinTimesSinPowerReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule023SinTimesSinPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm`, for ℝ and ℂ. -/
theorem rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm.conditions rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm.body rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hp, hm, -⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
  have p0 : env "p" + 1 ≠ 0 := fun h => hp ⟨-1, by push_cast; linear_combination h⟩
  have h3 : P.powDefined (env "e" * I.cos (env "a" + env "b" * t)) (env "m" + -1 * 2) :=
    by simpa using L.pow.shift_defined _ _ (-2) hF.self_of_nhds.1
  obtain ⟨-, hD⟩ := Section04_07_04.hasDerivAt_pow_mul_pow L (Section04_07_04.hasDerivAt_mul_cos L.fn (env "e") (env "a") (env "b") t)
    (Section04_07_04.hasDerivAt_mul_sin L.fn (env "g") (2 * env "a") (2 * env "b") t) h3 hF.self_of_nhds.2
  have x0 := L.pow.ne_zero _ _ hF.self_of_nhds.1
  have y0 := L.pow.ne_zero _ _ hF.self_of_nhds.2
  have g0 := left_ne_zero_of_mul y0
  have hq : P.pow (env "e" * I.cos (env "a" + env "b" * t)) (env "m" + -1 * 2) * (env "e" * I.cos (env "a" + env "b" * t)) ^ 2 =
      P.pow (env "e" * I.cos (env "a" + env "b" * t)) (env "m") := by
    have := L.pow.pow_add_int (env "e" * I.cos (env "a" + env "b" * t)) (env "m" + -1 * 2) 2 x0
    rw [← zpow_natCast, Nat.cast_ofNat, ← this]
    congr 1
    push_cast
    ring
  refine ⟨_, _, ((hD.const_mul (env "e" ^ 2)).mul_const (2 * env "b" * env "g" * (env "p" + 1))⁻¹), ?_, hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · obtain ⟨hs, hk⟩ := Section04_07_04.sin_and_cos_double_angle L.fn (env "a") (env "b") t
    have h6 := L.fn.sq (env "a" + env "b" * t)
    rw [← hq]
    rw [hs] at y0
    rw [hs, hk]
    have c0 := right_ne_zero_of_mul (right_ne_zero_of_mul y0)
    have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul y0))
    have e0 := left_ne_zero_of_mul x0
    clear hF hD hq h3
    generalize P.pow (env "e" * I.cos (env "a" + env "b" * t)) _ = A
    generalize P.pow (env "g" * _) _ = B
    generalize I.sin (env "a" + env "b" * t) = s at *
    generalize I.cos (env "a" + env "b" * t) = k at *
    field_simp
    linear_combination A * B * ((env "p" + 1) * h6 + s ^ 2 * hm)
  · exact ⟨⟨by simpa using L.pow.shift_defined _ _ (-2) hv.1, by simpa using L.pow.shift_defined _ _ 1 hv.2⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) g0) p0⟩

theorem rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm_holds_real : rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm.HoldsForAllExponents .real := rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm_holds_complex : rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm.HoldsForAllExponents .complex := rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm_holds_of_laws InterpretationLaws.complex

/-- `rubi04_07_04Rule009TwoSinPowersClosedForm`, for ℝ and ℂ. -/
theorem rubi04_07_04Rule009TwoSinPowersClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule009TwoSinPowersClosedForm.conditions rubi04_07_04Rule009TwoSinPowersClosedForm.body rubi04_07_04Rule009TwoSinPowersClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_07_04Rule009TwoSinPowersClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hp, hm, -⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
  have p0 : env "p" + 1 ≠ 0 := fun h => hp ⟨-1, by push_cast; linear_combination h⟩
  have h3 : P.powDefined (env "e" * I.sin (env "a" + env "b" * t)) (env "m" + -1 * 2) :=
    by simpa using L.pow.shift_defined _ _ (-2) hF.self_of_nhds.1
  obtain ⟨-, hD⟩ := Section04_07_04.hasDerivAt_pow_mul_pow L (Section04_07_04.hasDerivAt_mul_sin L.fn (env "e") (env "a") (env "b") t)
    (Section04_07_04.hasDerivAt_mul_sin L.fn (env "g") (2 * env "a") (2 * env "b") t) h3 hF.self_of_nhds.2
  have x0 := L.pow.ne_zero _ _ hF.self_of_nhds.1
  have y0 := L.pow.ne_zero _ _ hF.self_of_nhds.2
  have g0 := left_ne_zero_of_mul y0
  have hq : P.pow (env "e" * I.sin (env "a" + env "b" * t)) (env "m" + -1 * 2) * (env "e" * I.sin (env "a" + env "b" * t)) ^ 2 =
      P.pow (env "e" * I.sin (env "a" + env "b" * t)) (env "m") := by
    have := L.pow.pow_add_int (env "e" * I.sin (env "a" + env "b" * t)) (env "m" + -1 * 2) 2 x0
    rw [← zpow_natCast, Nat.cast_ofNat, ← this]
    congr 1
    push_cast
    ring
  refine ⟨_, _, ((hD.const_mul (-1 * env "e" ^ 2)).mul_const (2 * env "b" * env "g" * (env "p" + 1))⁻¹), ?_, hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · obtain ⟨hs, hk⟩ := Section04_07_04.sin_and_cos_double_angle L.fn (env "a") (env "b") t
    have h6 := L.fn.sq (env "a" + env "b" * t)
    rw [← hq]
    rw [hs] at y0
    rw [hs, hk]
    have c0 := right_ne_zero_of_mul (right_ne_zero_of_mul y0)
    have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul y0))
    have e0 := left_ne_zero_of_mul x0
    clear hF hD hq h3
    generalize P.pow (env "e" * I.sin (env "a" + env "b" * t)) _ = A
    generalize P.pow (env "g" * _) _ = B
    generalize I.sin (env "a" + env "b" * t) = s at *
    generalize I.cos (env "a" + env "b" * t) = k at *
    field_simp
    linear_combination A * B * (k ^ 2 * hm - (env "p" + 1) * h6)
  · exact ⟨⟨by simpa using L.pow.shift_defined _ _ (-2) hv.1, by simpa using L.pow.shift_defined _ _ 1 hv.2⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) g0) p0⟩

theorem rubi04_07_04Rule009TwoSinPowersClosedForm_holds_real : rubi04_07_04Rule009TwoSinPowersClosedForm.HoldsForAllExponents .real := rubi04_07_04Rule009TwoSinPowersClosedForm_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule009TwoSinPowersClosedForm_holds_complex : rubi04_07_04Rule009TwoSinPowersClosedForm.HoldsForAllExponents .complex := rubi04_07_04Rule009TwoSinPowersClosedForm_holds_of_laws InterpretationLaws.complex

/-- `rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm`, for ℝ and ℂ. -/
theorem rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.conditions rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.body rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hp, hm⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
  have p0 : env "p" + 1 ≠ 0 := fun h => hp ⟨-1, by push_cast; linear_combination h⟩
  have m0 : env "m" ≠ 0 := fun h => p0 (mul_left_cancel₀ (two_ne_zero (α := 𝕜)) (by linear_combination hm - h))
  obtain ⟨-, hD⟩ := Section04_07_04.hasDerivAt_pow_mul_pow L (Section04_07_04.hasDerivAt_mul_cos L.fn (env "e") (env "a") (env "b") t)
    (Section04_07_04.hasDerivAt_mul_sin L.fn (env "g") (2 * env "a") (2 * env "b") t) hF.self_of_nhds.1 hF.self_of_nhds.2
  have x0 := L.pow.ne_zero _ _ hF.self_of_nhds.1
  have y0 := L.pow.ne_zero _ _ hF.self_of_nhds.2
  have g0 := left_ne_zero_of_mul y0
  refine ⟨_, _, ((hD.const_mul (-1)).mul_const (env "b" * env "g" * env "m")⁻¹), ?_, hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · obtain ⟨hs, hk⟩ := Section04_07_04.sin_and_cos_double_angle L.fn (env "a") (env "b") t
    have h6 := L.fn.sq (env "a" + env "b" * t)

    rw [hs] at y0
    rw [hs, hk]
    have c0 := right_ne_zero_of_mul (right_ne_zero_of_mul y0)
    have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul y0))
    have e0 := left_ne_zero_of_mul x0
    clear hF hD
    generalize P.pow (env "e" * I.cos (env "a" + env "b" * t)) _ = A
    generalize P.pow (env "g" * _) _ = B
    generalize I.sin (env "a" + env "b" * t) = s at *
    generalize I.cos (env "a" + env "b" * t) = k at *
    field_simp
    linear_combination A * B * (1 - 2 * s ^ 2) * hm
  · exact ⟨⟨hv.1, by simpa using L.pow.shift_defined _ _ 1 hv.2⟩, mul_ne_zero (mul_ne_zero b0 g0) m0⟩

theorem rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm_holds_complex : rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.HoldsForAllExponents .complex := rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm_holds_of_laws InterpretationLaws.complex

/-- `rubi04_07_04Rule011TwoSinPowersClosedForm`, for ℝ and ℂ. -/
theorem rubi04_07_04Rule011TwoSinPowersClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule011TwoSinPowersClosedForm.conditions rubi04_07_04Rule011TwoSinPowersClosedForm.body rubi04_07_04Rule011TwoSinPowersClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_07_04Rule011TwoSinPowersClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hp, hm⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
  have p0 : env "p" + 1 ≠ 0 := fun h => hp ⟨-1, by push_cast; linear_combination h⟩
  have m0 : env "m" ≠ 0 := fun h => p0 (mul_left_cancel₀ (two_ne_zero (α := 𝕜)) (by linear_combination hm - h))
  obtain ⟨-, hD⟩ := Section04_07_04.hasDerivAt_pow_mul_pow L (Section04_07_04.hasDerivAt_mul_sin L.fn (env "e") (env "a") (env "b") t)
    (Section04_07_04.hasDerivAt_mul_sin L.fn (env "g") (2 * env "a") (2 * env "b") t) hF.self_of_nhds.1 hF.self_of_nhds.2
  have x0 := L.pow.ne_zero _ _ hF.self_of_nhds.1
  have y0 := L.pow.ne_zero _ _ hF.self_of_nhds.2
  have g0 := left_ne_zero_of_mul y0
  refine ⟨_, _, (hD.mul_const (env "b" * env "g" * env "m")⁻¹), ?_, hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · obtain ⟨hs, hk⟩ := Section04_07_04.sin_and_cos_double_angle L.fn (env "a") (env "b") t
    have h6 := L.fn.sq (env "a" + env "b" * t)

    rw [hs] at y0
    rw [hs, hk]
    have c0 := right_ne_zero_of_mul (right_ne_zero_of_mul y0)
    have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul y0))
    have e0 := left_ne_zero_of_mul x0
    clear hF hD
    generalize P.pow (env "e" * I.sin (env "a" + env "b" * t)) _ = A
    generalize P.pow (env "g" * _) _ = B
    generalize I.sin (env "a" + env "b" * t) = s at *
    generalize I.cos (env "a" + env "b" * t) = k at *
    field_simp
    linear_combination -A * B * ((1 - 2 * s ^ 2) * hm + 2 * env "m" * h6)
  · exact ⟨⟨hv.1, by simpa using L.pow.shift_defined _ _ 1 hv.2⟩, mul_ne_zero (mul_ne_zero b0 g0) m0⟩

theorem rubi04_07_04Rule011TwoSinPowersClosedForm_holds_complex : rubi04_07_04Rule011TwoSinPowersClosedForm.HoldsForAllExponents .complex := rubi04_07_04Rule011TwoSinPowersClosedForm_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The point `x = arccos(3/5) + π`, where `cos x = -3/5` and `sin x = -4/5`. -/
def Section04_07_04.thirdQuadrant : ℝ := Real.arccos (3 / 5) + Real.pi

theorem Section04_07_04.thirdQuadrant_cos : Complex.cos (thirdQuadrant : ℂ) = -(3 / 5) := by
  rw [← Complex.ofReal_cos, thirdQuadrant, Real.cos_add_pi, Real.cos_arccos (by norm_num) (by norm_num)]
  norm_num

theorem Section04_07_04.thirdQuadrant_sin : Complex.sin (thirdQuadrant : ℂ) = -(4 / 5) := by
  rw [← Complex.ofReal_sin, thirdQuadrant, Real.sin_add_pi, Real.sin_arccos,
    show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem Section04_07_04.thirdQuadrant_sin_two_mul : Complex.sin (2 * (thirdQuadrant : ℂ)) = ((24 / 25 : ℝ) : ℂ) := by
  rw [Complex.sin_two_mul, thirdQuadrant_cos, thirdQuadrant_sin]
  norm_num

theorem Section04_07_04.sqrt_ofReal {r : ℝ} (h : 0 ≤ r) : ComplexFunctions.sqrt (r : ℂ) = ((√r : ℝ) : ℂ) := by
  rw [ComplexFunctions.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow h]
  norm_num

/-- `ln(cos x + sin x + √sin 2x)` jumps at that point. -/
theorem Section04_07_04.not_continuousAt_log_cos_add_sin_at_thirdQuadrant {f : ℂ → ℂ} {k : ℂ} (hk : k ≠ 0) (hf : ContinuousAt f (thirdQuadrant : ℂ)) :
    ¬ ContinuousAt (fun v => f v + k * Complex.log (Complex.cos v + Complex.sin v + ComplexFunctions.sqrt (Complex.sin (2 * v))))
      (thirdQuadrant : ℂ) := by
  intro h
  have hS : Complex.sin (2 * (thirdQuadrant : ℂ)) ∈ Complex.slitPlane := by
    rw [thirdQuadrant_sin_two_mul, Complex.ofReal_mem_slitPlane]
    norm_num
  have h1 : HasStrictDerivAt ComplexFunctions.sqrt (2⁻¹ * (ComplexFunctions.sqrt (Complex.sin (2 * (thirdQuadrant : ℂ))))⁻¹)
      (Complex.sin (2 * (thirdQuadrant : ℂ))) := by
    have h2 := (hasStrictDerivAt_id (Complex.sin (2 * (thirdQuadrant : ℂ)))).cpow_const (c := 2⁻¹) hS
    have h3 := InverseFunctionDerivativeLaws.complex.root _ ⟨intValue?_two_complex, Or.inl hS⟩ (Complex.slitPlane_ne_zero hS)
    exact h2.congr_deriv (h2.hasDerivAt.unique h3)
  have h2 : HasStrictDerivAt (fun v : ℂ => Complex.sin (2 * v)) (Complex.cos (2 * (thirdQuadrant : ℂ)) * 2) (thirdQuadrant : ℂ) :=
    (Complex.hasStrictDerivAt_sin _).comp _ (((hasStrictDerivAt_id _).const_mul 2).congr_deriv (mul_one _))
  have h3 := ((Complex.hasStrictDerivAt_cos (thirdQuadrant : ℂ)).fun_add (Complex.hasStrictDerivAt_sin (thirdQuadrant : ℂ))).fun_add
    (h1.comp (thirdQuadrant : ℂ) h2)
  have r0 : (0 : ℝ) < √(24 / 25) := Real.sqrt_pos.2 (by norm_num)
  have r1 : √(24 / 25 : ℝ) < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num
  have e : Complex.cos (thirdQuadrant : ℂ) + Complex.sin (thirdQuadrant : ℂ) + ComplexFunctions.sqrt (Complex.sin (2 * (thirdQuadrant : ℂ))) =
      ((√(24 / 25) - 7 / 5 : ℝ) : ℂ) := by
    rw [thirdQuadrant_sin_two_mul, sqrt_ofReal (by norm_num), thirdQuadrant_cos, thirdQuadrant_sin]
    push_cast
    ring
  refine Section01_01_01_01.not_continuousAt_log_of_neg_real_value h3 ?_ ?_ ?_ ?_
  · rw [Complex.cos_two_mul, thirdQuadrant_sin_two_mul, sqrt_ofReal (by norm_num), thirdQuadrant_cos, thirdQuadrant_sin]
    have : (√(24 / 25 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    have h5 : (√(24 / 25 : ℝ) : ℂ) ≠ ((7 / 5 : ℝ) : ℂ) := by exact_mod_cast (by linarith : √(24 / 25 : ℝ) ≠ 7 / 5)
    intro h6
    field_simp at h6
    apply h5
    push_cast
    linear_combination h6 / 5
  · change (Complex.cos _ + Complex.sin _ + ComplexFunctions.sqrt (Complex.sin (2 * _))).re < 0
    rw [e, Complex.ofReal_re]
    linarith
  · change (Complex.cos _ + Complex.sin _ + ComplexFunctions.sqrt (Complex.sin (2 * _))).im = 0
    rw [e, Complex.ofReal_im]
  · refine ((h.sub hf).const_mul k⁻¹).congr (.of_forall fun v => ?_)
    simp only [Pi.sub_apply, add_sub_cancel_left, Function.comp_apply]
    field_simp

/-- `b = 1`, `d = 2`, `a = c = 0`. -/
def rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment (s : String) : ℂ := if s = "b" then 1 else if s = "d" then 2 else 0

theorem Section04_07_04.eventually_sin_two_mul_mem_slitPlane : ∀ᶠ v : ℂ in 𝓝 (thirdQuadrant : ℂ), Complex.sin (2 * v) ∈ Complex.slitPlane :=
  (by fun_prop : ContinuousAt (fun v : ℂ => Complex.sin (2 * v)) _).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by
    rw [thirdQuadrant_sin_two_mul, Complex.ofReal_mem_slitPlane]
    norm_num))

theorem Section04_07_04.continuousAt_arcsin_cos_sub_sin_at_thirdQuadrant : ContinuousAt (fun v : ℂ => ComplexFunctions.arcsin (Complex.cos v + -Complex.sin v)) (thirdQuadrant : ℂ) := by
  have h : 1 - (Complex.cos (thirdQuadrant : ℂ) + -Complex.sin (thirdQuadrant : ℂ)) ^ 2 ∈ Complex.slitPlane := by
    rw [thirdQuadrant_cos, thirdQuadrant_sin, show (1 : ℂ) - (-(3 / 5) + - -(4 / 5)) ^ 2 = ((24 / 25 : ℝ) : ℂ) by norm_num,
      Complex.ofReal_mem_slitPlane]
    norm_num
  exact ContinuousAt.comp (f := fun v : ℂ => Complex.cos v + -Complex.sin v) (g := ComplexFunctions.arcsin)
    (InverseFunctionDerivativeLaws.complex.arcsin _ h (Complex.slitPlane_ne_zero h)).continuousAt (by fun_prop)

/-- counterexample: at a = c = 0, b = 1, d = 2, x = arccos(3/5) + π, the result jumps, because
cos x + sin x + √sin 2x = √(24/25) - 7/5 < 0 is on the branch cut of the logarithm. -/
theorem rubi04_07_04Rule024CosOverSqrtSinClosedForm_not_holds_complex_integer_exponents : ¬ rubi04_07_04Rule024CosOverSqrtSinClosedForm.Holds .complex := by
  intro h
  have h1 := (h rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment (by
    intro c hc
    simp only [rubi04_07_04Rule024CosOverSqrtSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      norm_num [rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]) (Section04_07_04.thirdQuadrant : ℂ)
    (Section04_07_04.eventually_sin_two_mul_mem_slitPlane.mono fun v hv => by
      have h0 := (EllipticRadicandLaws.complex .none).root_ne_zero ⟨intValue?_two_complex, Or.inl hv⟩ (Complex.slitPlane_ne_zero hv)
      replace h0 : ComplexFunctions.sqrt (Complex.sin (2 * v)) ≠ 0 := h0
      simp [rubi04_07_04Rule024CosOverSqrtSinClosedForm, rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, hv, h0])).2.continuousAt
  refine Section04_07_04.not_continuousAt_log_cos_add_sin_at_thirdQuadrant (k := 2⁻¹) (f := fun v => -2⁻¹ * ComplexFunctions.arcsin (Complex.cos v + -Complex.sin v)) (by norm_num)
    (Section04_07_04.continuousAt_arcsin_cos_sub_sin_at_thirdQuadrant.const_mul _) (h1.congr (.of_forall fun v => ?_))
  simp [rubi04_07_04Rule024CosOverSqrtSinClosedForm, rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment, eval, FieldInterpretation.complex, intValue?_neg_one_complex]
  ring

/-- counterexample: at a = c = 0, b = 1, d = 2, x = arccos(3/5) + π, the result jumps, because
cos x + sin x + √sin 2x = √(24/25) - 7/5 < 0 is on the branch cut of the logarithm. -/
theorem rubi04_07_04Rule025SinOverSqrtSinClosedForm_not_holds_complex_integer_exponents : ¬ rubi04_07_04Rule025SinOverSqrtSinClosedForm.Holds .complex := by
  intro h
  have h1 := (h rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment (by
    intro c hc
    simp only [rubi04_07_04Rule025SinOverSqrtSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      norm_num [rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]) (Section04_07_04.thirdQuadrant : ℂ)
    (Section04_07_04.eventually_sin_two_mul_mem_slitPlane.mono fun v hv => by
      have h0 := (EllipticRadicandLaws.complex .none).root_ne_zero ⟨intValue?_two_complex, Or.inl hv⟩ (Complex.slitPlane_ne_zero hv)
      replace h0 : ComplexFunctions.sqrt (Complex.sin (2 * v)) ≠ 0 := h0
      simp [rubi04_07_04Rule025SinOverSqrtSinClosedForm, rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, hv, h0])).2.continuousAt
  refine Section04_07_04.not_continuousAt_log_cos_add_sin_at_thirdQuadrant (k := -2⁻¹) (f := fun v => -2⁻¹ * ComplexFunctions.arcsin (Complex.cos v + -Complex.sin v)) (by norm_num)
    (Section04_07_04.continuousAt_arcsin_cos_sub_sin_at_thirdQuadrant.const_mul _) (h1.congr (.of_forall fun v => ?_))
  simp [rubi04_07_04Rule025SinOverSqrtSinClosedForm, rubi04_07_04Rule024CosOverSqrtSinClosedForm.sharedSampleAssignment, eval, FieldInterpretation.complex, intValue?_neg_one_complex]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem Section04_07_04.arcsin_defined_at_cos_sub_sin {E : HeadInterpretation ℂ} {a b t : ℂ} (h : (complexAwayFromLogCut E).rootDefined ((complexAwayFromLogCut E).sin (2 * a + 2 * b * t)) 2)
    (h0 : (complexAwayFromLogCut E).sin (2 * a + 2 * b * t) ≠ 0) :
    (complexAwayFromLogCut E).fnDefined .arcsin ((complexAwayFromLogCut E).cos (a + b * t) + -1 * (complexAwayFromLogCut E).sin (a + b * t)) := by
  have e : 1 - ((complexAwayFromLogCut E).cos (a + b * t) + -1 * (complexAwayFromLogCut E).sin (a + b * t)) ^ 2 = (complexAwayFromLogCut E).sin (2 * a + 2 * b * t) := by
    rw [(sin_and_cos_double_angle (InterpretationLaws.complex_away_from_log_cut E).fn a b t).1]
    linear_combination -(InterpretationLaws.complex_away_from_log_cut E).fn.sq (a + b * t)
  change 1 - ((complexAwayFromLogCut E).cos (a + b * t) + -1 * (complexAwayFromLogCut E).sin (a + b * t)) ^ 2 ∈ Complex.slitPlane
  rw [e]
  exact h.2.resolve_right h0

/-- `rubi04_07_04Rule024CosOverSqrtSinClosedForm` over ℂ with a change: the points where cos u + sin u + √sin(c + d x) is a real number ≤ 0,
u = a + b x, are left out (`offCutComplex`). Without it: the integrand has a value there, but the logarithm jumps. -/
def rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := {rubi04_07_04Rule024CosOverSqrtSinClosedForm with
  id := rubi04_07_04Rule024CosOverSqrtSinClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [(.app2 .add (.app2 .add (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .root (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))]}

/-- The heads `rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate` uses. -/
def rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi04_07_04Rule024CosOverSqrtSinClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.conditions rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.body
    rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.offCutComplex :=
  branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e' he' => by
    obtain rfl := List.mem_singleton.1 he'
    have L := InterpretationLaws.complexWithHeads E
    replace hc := L.allConditionsHold_of_conditions hc
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_07_04Rule024CosOverSqrtSinClosedForm, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, variableExpression, integerExpression] at hc hF
    read_rule at hc hF
    obtain ⟨h1, ⟨-, h2⟩, -⟩ := hc
    obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
    rw [hc, hd] at hF
    refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, fun v => env "b" * ((FieldInterpretation.complex.withHeadInterpretation E).cos (env "a" + env "b" * v) -
      (FieldInterpretation.complex.withHeadInterpretation E).sin (env "a" + env "b" * v)) *
      ((FieldInterpretation.complex.withHeadInterpretation E).root ((FieldInterpretation.complex.withHeadInterpretation E).sin (2 * env "a" + 2 * env "b" * v)) 2)⁻¹ *
      ((FieldInterpretation.complex.withHeadInterpretation E).cos (env "a" + env "b" * v) + (FieldInterpretation.complex.withHeadInterpretation E).sin (env "a" + env "b" * v) +
        (FieldInterpretation.complex.withHeadInterpretation E).root ((FieldInterpretation.complex.withHeadInterpretation E).sin (2 * env "a" + 2 * env "b" * v)) 2), ?_⟩
    · read_rule
      rw [hc, hd]
      exact hv.1
    · filter_upwards [hF.filter_mono nhdsWithin_le_nhds, Section04_07_04.cos_sub_sin_zeros_isolated (a := env "a") L.fn b0] with v hv h3
      obtain ⟨h4, h5⟩ := Section04_07_04.hasDerivAt_cos_add_sin_add_sqrt_sin_double L (inverseFunctionDerivativeLaws_complexWithHeads E) hv.1 hv.2
      simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      rw [hc, hd]
      exact ⟨h5, mul_ne_zero (mul_ne_zero (mul_ne_zero b0 h3) (inv_ne_zero hv.2)) h4⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.heads rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.heads])
    (fun E _ => rubi04_07_04Rule024CosOverSqrtSinClosedForm_branch_cuts_thin_complex E) fun E _ env hc t hF => ?_
  simp only [rubi04_07_04Rule024CosOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_07_04Rule024CosOverSqrtSinClosedForm, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, variableExpression, integerExpression,
    forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
  have L := InterpretationLaws.complex_away_from_log_cut E
  have ic : InverseFunctionDerivativeLaws (complexAwayFromLogCut E) := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
  have d0 : 2 * env "b" ≠ 0 := mul_ne_zero two_ne_zero b0
  obtain ⟨⟨h3, h4⟩, h5⟩ := hF.self_of_nhds
  have h6 := L.ne_zero_of_root_ne_zero h3 h4
  obtain ⟨h7, h8⟩ := Section04_07_04.hasDerivAt_cos_add_sin_add_sqrt_sin_double L ic h3 h4
  refine ⟨_, _, (((Section04_07_04.hasDerivAt_arcsin_cos_sub_sin L.fn ic (Section04_07_04.arcsin_defined_at_cos_sub_sin h3 h6) h6).const_mul (-1)).mul_const (2 * env "b")⁻¹).fun_add
    (((IsLogarithmOn.complex_away_from_log_cut E).comp h8 h5).mul_const (2 * env "b")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · generalize (complexAwayFromLogCut E).root ((complexAwayFromLogCut E).sin (2 * env "a" + 2 * env "b" * t)) 2 = r at *
    generalize (complexAwayFromLogCut E).sin (env "a" + env "b" * t) = s at *
    generalize (complexAwayFromLogCut E).cos (env "a" + env "b" * t) = k at *
    field_simp
    ring
  · exact ⟨⟨Section04_07_04.arcsin_defined_at_cos_sub_sin hv.1.1 (L.ne_zero_of_root_ne_zero hv.1.1 hv.1.2), d0⟩, ⟨hv.1.1, hv.2⟩, d0⟩

/-- `rubi04_07_04Rule025SinOverSqrtSinClosedForm` over ℂ with a change: the points where cos u + sin u + √sin(c + d x) is a real number ≤ 0,
u = a + b x, are left out (`offCutComplex`). Without it: the integrand has a value there, but the logarithm jumps. -/
def rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := {rubi04_07_04Rule025SinOverSqrtSinClosedForm with
  id := rubi04_07_04Rule025SinOverSqrtSinClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [(.app2 .add (.app2 .add (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .root (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))]}

/-- The heads `rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate` uses. -/
def rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi04_07_04Rule025SinOverSqrtSinClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.conditions rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.body
    rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.offCutComplex :=
  branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e' he' => by
    obtain rfl := List.mem_singleton.1 he'
    have L := InterpretationLaws.complexWithHeads E
    replace hc := L.allConditionsHold_of_conditions hc
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_07_04Rule025SinOverSqrtSinClosedForm, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, variableExpression, integerExpression] at hc hF
    read_rule at hc hF
    obtain ⟨h1, ⟨-, h2⟩, -⟩ := hc
    obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
    rw [hc, hd] at hF
    refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, fun v => env "b" * ((FieldInterpretation.complex.withHeadInterpretation E).cos (env "a" + env "b" * v) -
      (FieldInterpretation.complex.withHeadInterpretation E).sin (env "a" + env "b" * v)) *
      ((FieldInterpretation.complex.withHeadInterpretation E).root ((FieldInterpretation.complex.withHeadInterpretation E).sin (2 * env "a" + 2 * env "b" * v)) 2)⁻¹ *
      ((FieldInterpretation.complex.withHeadInterpretation E).cos (env "a" + env "b" * v) + (FieldInterpretation.complex.withHeadInterpretation E).sin (env "a" + env "b" * v) +
        (FieldInterpretation.complex.withHeadInterpretation E).root ((FieldInterpretation.complex.withHeadInterpretation E).sin (2 * env "a" + 2 * env "b" * v)) 2), ?_⟩
    · read_rule
      rw [hc, hd]
      exact hv.1
    · filter_upwards [hF.filter_mono nhdsWithin_le_nhds, Section04_07_04.cos_sub_sin_zeros_isolated (a := env "a") L.fn b0] with v hv h3
      obtain ⟨h4, h5⟩ := Section04_07_04.hasDerivAt_cos_add_sin_add_sqrt_sin_double L (inverseFunctionDerivativeLaws_complexWithHeads E) hv.1 hv.2
      simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      rw [hc, hd]
      exact ⟨h5, mul_ne_zero (mul_ne_zero (mul_ne_zero b0 h3) (inv_ne_zero hv.2)) h4⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.heads rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate.heads])
    (fun E _ => rubi04_07_04Rule025SinOverSqrtSinClosedForm_branch_cuts_thin_complex E) fun E _ env hc t hF => ?_
  simp only [rubi04_07_04Rule025SinOverSqrtSinClosedFormAwayFromBranchCutsNondegenerate, rubi04_07_04Rule025SinOverSqrtSinClosedForm, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, variableExpression, integerExpression,
    forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
  have L := InterpretationLaws.complex_away_from_log_cut E
  have ic : InverseFunctionDerivativeLaws (complexAwayFromLogCut E) := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
  have d0 : 2 * env "b" ≠ 0 := mul_ne_zero two_ne_zero b0
  obtain ⟨⟨h3, h4⟩, h5⟩ := hF.self_of_nhds
  have h6 := L.ne_zero_of_root_ne_zero h3 h4
  obtain ⟨h7, h8⟩ := Section04_07_04.hasDerivAt_cos_add_sin_add_sqrt_sin_double L ic h3 h4
  refine ⟨_, _, (((Section04_07_04.hasDerivAt_arcsin_cos_sub_sin L.fn ic (Section04_07_04.arcsin_defined_at_cos_sub_sin h3 h6) h6).const_mul (-1)).mul_const (2 * env "b")⁻¹).fun_add
    ((((IsLogarithmOn.complex_away_from_log_cut E).comp h8 h5).const_mul (-1)).mul_const (2 * env "b")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · generalize (complexAwayFromLogCut E).root ((complexAwayFromLogCut E).sin (2 * env "a" + 2 * env "b" * t)) 2 = r at *
    generalize (complexAwayFromLogCut E).sin (env "a" + env "b" * t) = s at *
    generalize (complexAwayFromLogCut E).cos (env "a" + env "b" * t) = k at *
    field_simp
    ring
  · exact ⟨⟨Section04_07_04.arcsin_defined_at_cos_sub_sin hv.1.1 (L.ne_zero_of_root_ne_zero hv.1.1 hv.1.2), d0⟩, ⟨hv.1.1, hv.2⟩, d0⟩

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_04Rule006CosPowerTimesSinPowerRewriting_holds_complex_integer_exponents : rubi04_07_04Rule006CosPowerTimesSinPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting, rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.complex] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_04Rule006CosPowerTimesSinPowerRewriting_holds_complex : rubi04_07_04Rule006CosPowerTimesSinPowerRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting, rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.complex] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_04Rule006CosPowerTimesSinPowerRewriting_holds_real : rubi04_07_04Rule006CosPowerTimesSinPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting, rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_04Rule006CosPowerTimesSinPowerRewriting_holds_real_integer_exponents : rubi04_07_04Rule006CosPowerTimesSinPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting, rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_04Rule007TwoSinPowersRewriting_holds_complex_integer_exponents : rubi04_07_04Rule007TwoSinPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate) rfl [(.ne (.pow (.var "f") (.var "p")) (.int 0))]
    (by simp [rubi04_07_04Rule007TwoSinPowersRewriting, rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule007TwoSinPowersRewriting])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_07_04Rule007TwoSinPowersRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule007TwoSinPowersRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.complex] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_04Rule007TwoSinPowersRewriting_holds_complex : rubi04_07_04Rule007TwoSinPowersRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate) rfl [(.ne (.pow (.var "f") (.var "p")) (.int 0))]
    (by simp [rubi04_07_04Rule007TwoSinPowersRewriting, rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule007TwoSinPowersRewriting])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_07_04Rule007TwoSinPowersRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule007TwoSinPowersRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.complex] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_04Rule007TwoSinPowersRewriting_holds_real : rubi04_07_04Rule007TwoSinPowersRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate) rfl [(.ne (.pow (.var "f") (.var "p")) (.int 0))]
    (by simp [rubi04_07_04Rule007TwoSinPowersRewriting, rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule007TwoSinPowersRewriting])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_07_04Rule007TwoSinPowersRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule007TwoSinPowersRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_04Rule007TwoSinPowersRewriting_holds_real_integer_exponents : rubi04_07_04Rule007TwoSinPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate) rfl [(.ne (.pow (.var "f") (.var "p")) (.int 0))]
    (by simp [rubi04_07_04Rule007TwoSinPowersRewriting, rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule007TwoSinPowersRewriting])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_07_04Rule007TwoSinPowersRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule007TwoSinPowersRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_04Rule007TwoSinPowersRewritingNondegenerate_holds_real_integer_exponents
