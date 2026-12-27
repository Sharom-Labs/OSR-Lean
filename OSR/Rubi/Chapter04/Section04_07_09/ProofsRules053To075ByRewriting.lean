module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules032To079WithSinOrCosOfFunctionOrReciprocal
public import OSR.Toolkit.HyperbolicDoubleAngle
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
open OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K]

/-- The reduction is pointwise in the arbitrary weight. -/
theorem rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting.conditions rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting.body rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting.integrals[0].2 (.int 1) :=
  weightedRecurrenceStep_hyperbolic_double_angle I (.app1 .sin) I.sin (fun _ => True) (fun _ _ => rfl) (fun _ _ => by simp [Defined])

theorem rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting_holds_real_integer_exponents : rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting_weightedRecurrenceStep _)

theorem rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting_holds_complex_integer_exponents : rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting_weightedRecurrenceStep _)

/-- The reduction is pointwise in the arbitrary weight. -/
theorem rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting.conditions rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting.body rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting.integrals[0].2 (.int 1) :=
  weightedRecurrenceStep_hyperbolic_double_angle I (.app1 .cos) I.cos (fun _ => True) (fun _ _ => rfl) (fun _ _ => by simp [Defined])

theorem rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting_holds_real_integer_exponents : rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting_weightedRecurrenceStep _)

theorem rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting_holds_complex_integer_exponents : rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting_weightedRecurrenceStep _)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
open OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

theorem rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_weightedRecurrenceStep (I : FieldInterpretation K)
    (angle : ∀ a, I.sin (2*a)=2*I.sin a*I.cos a) :
    WeightedRecurrenceStep I rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.conditions rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.body rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.integrals[0].2 reciprocalOfTwoPowerP := by
  intro env guards z weight src
  have eq := guards conditionWEqualsV (by simp [rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting])
  simp [Condition.Holds,Defined,eval] at eq
  have hp := guards (.int (variableExpression "p")) (by simp [rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting])
  simp [Condition.Holds,Defined,eval] at hp
  rcases h : I.toInt? (env "p") with _|n
  · simp [h] at hp
  have hi := I.toInt?_cast (-1)
  have im : I.toInt? (-1:K)=some (-1) := by simpa using hi
  simp [rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting,Defined,eval,assignmentWithUAndX,h,eq] at src
  obtain ⟨dn,de⟩ := zpow_mul_zpow_eq_double_angle_zpow _ _ _ n (angle (env "v")) src.1 src.2
  have nz : (2:K)^n ≠ 0 := zpow_ne_zero _ two_ne_zero
  have fact : weight*(I.sin (env "v"))^n*(I.cos (env "v"))^n =
      ((2:K)^n)⁻¹*(weight*(I.sin (2*env "v"))^n) := by
    linear_combination weight*de
  simpa [rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting,Defined,eval,assignmentWithUAndX,h,eq,im,nz] using And.intro dn fact

theorem rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_holds_real_integer_exponents : rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (by decide)
  (rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_weightedRecurrenceStep .real (fun a => Real.sin_two_mul a))

theorem rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_holds_complex_integer_exponents : rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (by decide)
  (rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_weightedRecurrenceStep .complex (fun a => Complex.sin_two_mul a))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem Section04_07_09.two_a_add_b_sub_cos_double_eq_sin_sq (a b z : ℝ) : (2*a+b)+-(b*Real.cos (2*z)) = 2*(a+b*(Real.sin z)^2) := by
  rw [Real.cos_two_mul_eq_one_sub]
  ring

theorem rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting_holds_real_integer_exponents : rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting.Holds .real := by
  apply Toolkit.reductionHolds_const_mul_integral rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting.body (rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting.integrals[0]!).2 (Toolkit.leftFactorOrSelf rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting.result) (by decide)
  intro env guards t source
  have gm := guards _ (show rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting.conditions[1]! ∈ rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting.conditions by simp [rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting])
  have gn := guards _ (show rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting.conditions[3]! ∈ rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting.conditions by simp [rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting])
  normalise [rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting,Condition.Holds, Defined, eval, FieldInterpretation.real] at gm gn
  obtain ⟨j,hj⟩ := gm
  obtain ⟨k,hk⟩ := gn
  have dbl (w : ℝ) : 2*env "c" + 2*env "d"*w = 2*(env "c"+env "d"*w) := by ring
  have htwo : (2:ℝ)^k ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨?_,?_,?_⟩
  · normalise [rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting,Toolkit.leftFactorOrSelf,Defined,eval,FieldInterpretation.real,hk,htwo]
  · filter_upwards [source] with w hw
    normalise [rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting,Defined,eval,FieldInterpretation.real,hj,hk,dbl,Section04_07_09.two_a_add_b_sub_cos_double_eq_sin_sq] at hw ⊢
    tauto
  · normalise [rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting,Toolkit.leftFactorOrSelf,eval,FieldInterpretation.real,hj,hk,dbl,Section04_07_09.two_a_add_b_sub_cos_double_eq_sin_sq,mul_zpow]
    field_simp [htwo]

theorem Section04_07_09.two_a_add_b_add_cos_double_eq_cos_sq (a b z : ℝ) : (2*a+b)+b*Real.cos (2*z) = 2*(a+b*(Real.cos z)^2) := by
  rw [Real.cos_two_mul]
  ring

theorem rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting_holds_real_integer_exponents : rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting.Holds .real := by
  apply Toolkit.reductionHolds_const_mul_integral rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting.body (rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting.integrals[0]!).2 (Toolkit.leftFactorOrSelf rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting.result) (by decide)
  intro env guards t source
  have gm := guards _ (show rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting.conditions[1]! ∈ rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting.conditions by simp [rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting])
  have gn := guards _ (show rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting.conditions[3]! ∈ rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting.conditions by simp [rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting])
  normalise [rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting,Condition.Holds, Defined, eval, FieldInterpretation.real] at gm gn
  obtain ⟨j,hj⟩ := gm
  obtain ⟨k,hk⟩ := gn
  have dbl (w : ℝ) : 2*env "c" + 2*env "d"*w = 2*(env "c"+env "d"*w) := by ring
  have htwo : (2:ℝ)^k ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨?_,?_,?_⟩
  · normalise [rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting,Toolkit.leftFactorOrSelf,Defined,eval,FieldInterpretation.real,hk,htwo]
  · filter_upwards [source] with w hw
    normalise [rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting,Defined,eval,FieldInterpretation.real,hj,hk,dbl,Section04_07_09.two_a_add_b_add_cos_double_eq_cos_sq] at hw ⊢
    tauto
  · normalise [rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting,Toolkit.leftFactorOrSelf,eval,FieldInterpretation.real,hj,hk,dbl,Section04_07_09.two_a_add_b_add_cos_double_eq_cos_sq,mul_zpow]
    field_simp [htwo]

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `sin u cos u = sin(2 u)/2` proves `rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting`. -/
theorem rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (h2 : (2 : 𝕜) ≠ 0)
    (hS : ∀ b c d w : 𝕜, b * I.sin (2 * c + 2 * d * w) * 2⁻¹ =
      b * I.sin (c + d * w) * I.cos (c + d * w)) :
    ReductionHolds I "x" rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting.conditions rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting.body rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting.result
      rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting,
      Toolkit.linearCPlusDTimesX, Defined, eval, Toolkit.toInt_neg_one, hS, h2] at hw ⊢
    exact hw
  · exact Eventually.of_forall fun _ => by simp [rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting, Defined]
  · simp only [rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting.integrals.map (·.1)) Φ "x" w)
        rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting,
      Toolkit.linearCPlusDTimesX, eval, Toolkit.toInt_neg_one, hS]

theorem rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting_holds_real_integer_exponents : rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting.Holds .real := by
  refine rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting_holds_of_laws_integer_exponents FieldInterpretation.real two_ne_zero fun b c d w => ?_
  simp only [FieldInterpretation.real]
  rw [show 2 * c + 2 * d * w = 2 * (c + d * w) by ring, Real.sin_two_mul]
  ring

theorem rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting_holds_complex_integer_exponents : rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting.Holds .complex := by
  refine rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex two_ne_zero fun b c d w => ?_
  simp only [FieldInterpretation.complex]
  rw [show 2 * c + 2 * d * w = 2 * (c + d * w) by ring, Complex.sin_two_mul]
  ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting_holds_real_integer_exponents : rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting.conditions rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting.body rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting.result rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hc2 : ∀ w : ℝ, Real.cos (2 * env "d" + 2 * env "e" * w) = 2 * Real.cos (env "d" + env "e" * w) ^ 2 - 1 := by
    intro w; rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, Real.cos_two_mul]
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting, Defined, eval, FieldInterpretation.real, hk_m] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hc2, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * w)
    generalize Real.sin (env "d" + env "e" * w) = S at *
    generalize Real.cos (env "d" + env "e" * w) = C at *
    have hSUB : S ^ 2 = 1 - C ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := hw
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "b" + env "c" * ((1 - C ^ 2) / C ^ 2) = (env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1)) / (2 * (C ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    exact ⟨hf, hN⟩
  · exact Eventually.of_forall fun w => by simp [rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting.result) = fun w => 2 * Φ "I1" w := by
      funext w; simp [rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    have ht := hF.self_of_nhds
    refine (hΦ.const_mul 2).congr_deriv ?_
    simp [rubi04_07_09Rule074LinearPowerTimesSecSquaredOverQuadraticBinomialInTanRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hc2, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    have hSUB : S ^ 2 = 1 - C ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := ht
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "b" + env "c" * ((1 - C ^ 2) / C ^ 2) = (env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1)) / (2 * (C ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    rw [key]
    field_simp

theorem rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting_holds_real_integer_exponents : rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting.conditions rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting.body rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting.result rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hc2 : ∀ w : ℝ, Real.cos (2 * env "d" + 2 * env "e" * w) = 2 * Real.cos (env "d" + env "e" * w) ^ 2 - 1 := by
    intro w; rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, Real.cos_two_mul]
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting, Defined, eval, FieldInterpretation.real, hk_m] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hc2, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * w)
    generalize Real.sin (env "d" + env "e" * w) = S at *
    generalize Real.cos (env "d" + env "e" * w) = C at *
    have hSUB : S ^ 2 = 1 - C ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := hw
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "b" + env "a" * (C ^ 2)⁻¹ + env "c" * ((1 - C ^ 2) / C ^ 2) = (2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1)) / (2 * (C ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : 2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    exact ⟨hf, hN⟩
  · exact Eventually.of_forall fun w => by simp [rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting.result) = fun w => 2 * Φ "I1" w := by
      funext w; simp [rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    have ht := hF.self_of_nhds
    refine (hΦ.const_mul 2).congr_deriv ?_
    simp [rubi04_07_09Rule075LinearPowerTimesSecSquaredOverSumOfSecAndTanRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hc2, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    have hSUB : S ^ 2 = 1 - C ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := ht
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "b" + env "a" * (C ^ 2)⁻¹ + env "c" * ((1 - C ^ 2) / C ^ 2) = (2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1)) / (2 * (C ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : 2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    rw [key]
    field_simp

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `2 (a + b cos² u + c sin² u) = 2a + b + c + (b - c) cos 2u`. -/
theorem rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hpy : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1)
    (hc2 : ∀ u : 𝕜, I.cos (2 * u) = 2 * I.cos u ^ 2 - 1) :
    ReductionHolds I "x" rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting.conditions rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting.body rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting.result
      rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting.integrals := by
  intro env _ t hF
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have key : ∀ w : 𝕜, 2 * env "a" + env "b" + env "c" +
      (env "b" + -env "c") * I.cos (2 * env "d" + 2 * env "e" * w) =
      2 * (env "a" + env "b" * I.cos (env "d" + env "e" * w) ^ 2 +
        env "c" * I.sin (env "d" + env "e" * w) ^ 2) := by
    intro w
    have h := hc2 (env "d" + env "e" * w)
    have hp := hpy (env "d" + env "e" * w)
    rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, h]
    linear_combination (-2 * env "c") * hp
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting, Defined, eval, Toolkit.toInt_neg_one I, Toolkit.toInt_two I] at hw ⊢
    exact ⟨hw.1, by rw [key]; exact mul_ne_zero h2 hw.2⟩
  · exact Eventually.of_forall fun _ => by simp [rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting, Defined]
  · simp only [rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting.integrals.map (·.1)) Φ "x" w)
        rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting.result) = fun w => 2 * Φ "I1" w := by
      funext w
      simp [rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine (hΦ.const_mul _).congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting, eval, Toolkit.toInt_neg_one I, Toolkit.toInt_two I]
    rw [key]
    generalize (match I.toInt? (env "m") with
      | some n => (env "f" + env "g" * t) ^ n
      | none => 0) = M
    rw [mul_inv]
    linear_combination (M * (env "a" + env "b" * I.cos (env "d" + env "e" * t) ^ 2 +
      env "c" * I.sin (env "d" + env "e" * t) ^ 2)⁻¹) * mul_inv_cancel₀ h2

theorem rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting_holds_real_integer_exponents : rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting.Holds .real :=
  rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting_holds_of_laws_integer_exponents FieldInterpretation.real (fun u => Real.sin_sq_add_cos_sq u) (fun u => Real.cos_two_mul u)

theorem rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting_holds_complex_integer_exponents : rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting.Holds .complex :=
  rubi04_07_09Rule073LinearPowerOverSumOfCosAndSinRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex (fun u => Complex.sin_sq_add_cos_sq u)
    (fun u => Complex.cos_two_mul u)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.7.9 #53: rewriting as another integral. -/
theorem rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting.conditions
      rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting.body rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting.result
      rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v_, env "w" = w at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have he1 := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1
  have hb20 := K.ne_zero _ _ hb2
  have hd1 : P.powDefined (I.sin w) (p + q) := by
    have h := hb1
    exact (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (p + q) h hb2 (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hb1w := al.ne_zero _ _ hb1
  have hb2w := al.ne_zero _ _ hb2
  have hp1 : P.pow (I.sin w) (p + q) = P.pow (I.sin w) p * P.pow (I.sin w) q := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (p + q) hb1 hb2 (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear h1 hp1
  generalize P.pow (I.sin w) (p + q) = W1 at *
  generalize P.pow (I.sin w) p = W2 at *
  generalize P.pow (I.sin w) q = W3 at *
  have hsc3 := fc.sq w
  generalize I.sin w = sn1 at *
  generalize I.cos w = cs1 at *
  field_simp

theorem rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting_holds_real : rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting.HoldsForAllExponents .real :=
  rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting_holds_off_all_cuts : rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting.HoldsOffAllCuts .complex :=
  rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex PowerAlgebraLaws.complex

omit [CharZero 𝕜] in
/-- 4.7.9 #54: rewriting as another integral. -/
theorem rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting.conditions
      rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting.body rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting.result
      rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v_, env "w" = w at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have he1 := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1
  have hb20 := K.ne_zero _ _ hb2
  have hd1 : P.powDefined (I.cos w) (p + q) := by
    have h := hb1
    exact (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (p + q) h hb2 (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hb1w := al.ne_zero _ _ hb1
  have hb2w := al.ne_zero _ _ hb2
  have hp1 : P.pow (I.cos w) (p + q) = P.pow (I.cos w) p * P.pow (I.cos w) q := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (p + q) hb1 hb2 (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear h1 hp1
  generalize P.pow (I.cos w) (p + q) = W1 at *
  generalize P.pow (I.cos w) p = W2 at *
  generalize P.pow (I.cos w) q = W3 at *
  have hsc3 := fc.sq w
  generalize I.sin w = sn1 at *
  generalize I.cos w = cs1 at *
  field_simp

theorem rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting_holds_real : rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting.HoldsForAllExponents .real :=
  rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting_holds_off_all_cuts : rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting.HoldsOffAllCuts .complex :=
  rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi
