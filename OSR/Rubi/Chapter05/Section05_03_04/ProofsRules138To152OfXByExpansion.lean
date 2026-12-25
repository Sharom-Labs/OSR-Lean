module

public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules001To161
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion_holds_real_integer_exponents : rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.Holds .real := Toolkit.mul_linear_mul_expansion_holds _ _ _ _

theorem rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion_holds_complex_integer_exponents : rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.Holds .complex := Toolkit.mul_linear_mul_expansion_holds _ _ _ _

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.conditions rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.body rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.result rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
  · simp only [rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.integrals.map (·.1)) Φ "x" w) rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.result) =
        fun w => eval I env (.var "d") * Φ "I1" w + eval I env (.var "e") * Φ "I2" w := by
      funext w; simp [rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    try ring

theorem rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.conditions rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.body rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.result rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
  · simp only [rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.integrals.map (·.1)) Φ "x" w) rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.result) =
        fun w => eval I env (.var "a") * Φ "I1" w + eval I env (.var "b") * Φ "I2" w := by
      funext w; simp [rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    try ring

theorem rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.conditions rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.body rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.result rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
  · simp only [rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.integrals.map (·.1)) Φ "x" w) rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.result) =
        fun w => eval I env (.var "a") * Φ "I1" w + eval I env (.var "b") * Φ "I2" w := by
      funext w; simp [rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    try ring

theorem rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion_holds_real_integer_exponents : rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.Holds .real := rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion_holds_complex_integer_exponents : rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.Holds .complex := rubi05_03_04Rule152LinearInLogOfQuadraticBinomialTimesLinearInArctanOverXExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion_holds_real_integer_exponents : rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.Holds .real := rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion_holds_complex_integer_exponents : rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion.Holds .complex := rubi05_03_04Rule150LogOfQuadraticBinomialTimesLinearInArctanOverXExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion_holds_real_integer_exponents : rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.Holds .real := rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion_holds_complex_integer_exponents : rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.Holds .complex := rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion_holds_real_integer_exponents : rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.conditions rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.body rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.result rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (env "a")).add (hΦ2.const_mul (env "b")))
    convert hD using 1
    · funext v
      simp [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion_holds_complex_integer_exponents : rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.conditions rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.body rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.result rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (env "a")).add (hΦ2.const_mul (env "b")))
    convert hD using 1
    · funext v
      simp [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi05_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.4 #132: splitting into two integrals. -/
theorem rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.conditions
      rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.body rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.result
      rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.integrals := by
  intro env _ t hF
  simp [rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc, hbd⟩, hbe⟩ := hF
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n) ^ 2 = 0 ∨ P.powDefined (1 + (c * P.pow x n) ^ 2)
    (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbdi h1 h2
  generalize I.arctan (c * P.pow t n) = z1 at *
  generalize I.ln (d * P.pow t m) = ln1 at *
  generalize P.pow t m = W1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (c * W2) ^ 2 = 1 + c ^ 2 * W2 ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * W2 ^ 2 = zW at *
  field_simp

theorem rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion_holds_real : rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion.HoldsForAllExponents .real :=
  rubi05_03_04Rule144LogOfXPowerTimesLinearInArctanOfXPowerOverXExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real LogDerivativeLaws.real

omit [CharZero 𝕜] in
/-- 5.3.4 #145: splitting into two integrals. -/
theorem rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.conditions
      rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.body rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.result
      rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.integrals := by
  intro env _ t hF
  simp [rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  have hbei : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n)⁻¹ ^ 2 = 0 ∨ P.powDefined
    (1 + (c * P.pow x n)⁻¹ ^ 2) (-1) :=
    hbe.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hbei0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbei.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbei h1 h2
  generalize I.arctan ((c * P.pow t n)⁻¹) = z1 at *
  generalize I.ln (d * P.pow t m) = ln1 at *
  generalize P.pow t m = W1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (c * W2)⁻¹ ^ 2 = (1 + c ^ 2 * W2 ^ 2) * ((c * W2) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * W2 ^ 2 ≠ 0 := left_ne_zero_of_mul hbei0
  generalize hzW : 1 + c ^ 2 * W2 ^ 2 = zW at *
  field_simp

theorem rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion_holds_real : rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.HoldsForAllExponents .real :=
  rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real LogDerivativeLaws.real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.conditions rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.body rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.result rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.integrals :=
        by
  refine L.reduction_holds (derivative% rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "q" = q, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨⟨H6, H7⟩, H8⟩, H9, H10⟩, H11⟩ := hF
  have hn1 : a + I.arctan (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c * x)⁻¹) (e := (k2 : 𝕜)) (r := (a + I.arctan (c
      * x)⁻¹ * b) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.arctan (c * x)⁻¹ = (a + I.arctan (c * x)⁻¹ * b) by ring, ])
  have hn2 : a + I.arctan (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c * x)) (e := (k1 : 𝕜)) (r := (a + I.arctan (c
      * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, ])
  have hz1 : (a + I.arctan (c * x)⁻¹ * b) ^ (k2 + 1) = (a + I.arctan (c * x)⁻¹ * b) ^ k2
      * (a + I.arctan (c * x)⁻¹
      * b) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c
      * x)⁻¹) (e := (k2 : 𝕜) + 1) (r := (a + I.arctan (c * x)⁻¹ * b) ^ k2 * (a + I.arctan (c
      * x)⁻¹ * b)) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c * x)⁻¹ = (a + I.arctan (c * x)⁻¹ * b) by ring, hz1])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c
      * x)⁻¹) (e := (k2 : 𝕜) + 1 + -1) (r := (a + I.arctan (c * x)⁻¹
      * b) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show a + b * I.arctan (c * x)⁻¹ = (a + I.arctan (c * x)⁻¹ * b) by ring, ])
  have hz2 : (a + I.arctan (c * x) * b) ^ (k1 - 1) = (a + I.arctan (c * x) * b) ^ k1
      * (a + I.arctan (c * x)
      * b)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c
      * x)) (e := (k1 : 𝕜) + -1) (r := (a + I.arctan (c * x) * b) ^ k1 * (a + I.arctan (c * x)
      * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, hz2])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c * x)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + I.arctan (c * x) * b) ^ k1 * (a + I.arctan (c * x)
      * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn3 : (k2 : 𝕜) + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 1 1 1
      (by decide) Ho1' Hg1 (by push_cast; linear_combination (1) * h0))
      (fun Ho1' => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination (1) * (h0 - (1) * Ho1')))
  have hn4 : b * c * d * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * d * ((k2 : 𝕜) + 1) = b * c * d * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H4)) (hn3)
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨⟨H6, H7⟩, hp3.1⟩, H9, hp6.1⟩, H11⟩, ⟨⟨⟨⟨⟨⟨H6, H7⟩, hp3.1⟩, H9, hp2.1⟩, hn4⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H7 rfl, fun _ => FunctionHasDerivativeAt.arctan ac H9 rfl⟩, ?_⟩
  have hn6 : x ≠ 0 := fun h => H6 (by linear_combination c * h)
  have hx1 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H7)
  have hn7 : a + I.arctan (c * x) * b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx2 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H9)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize I.arctan (c * x) = X2 at *
  generalize (a + X1 * b) ^ k2 = X3 at *
  generalize (a + X2 * b) ^ k1 = X4 at *
  generalize eD1 : 1 + (c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : a + X2 * b = D2 at *
  generalize eD3 : 1 + (c * x) ^ 2 = D3 at *
  generalize eD4 : (k2 : 𝕜) + 1 = D4 at *
  generalize eD5 : d + c ^ 2 * d * x ^ 2 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.conditions rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.body rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.result rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.integrals :=
        by
  refine L.reduction_holds (derivative% rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "q" = q, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, ⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hn1 : a + I.arctan (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c * x)) (e := (k2 : 𝕜)) (r := (a + I.arctan (c
      * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, ])
  have hn2 : a + I.arctan (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.arctan (c
      * x)⁻¹ * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.arctan (c * x)⁻¹ = (a + I.arctan (c * x)⁻¹ * b) by ring, ])
  have hz1 : (a + I.arctan (c * x) * b) ^ (k2 + 1) = (a + I.arctan (c * x) * b) ^ k2
      * (a + I.arctan (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c
      * x)) (e := (k2 : 𝕜) + 1) (r := (a + I.arctan (c * x) * b) ^ k2 * (a + I.arctan (c * x)
      * b)) (k2 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, hz1])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c
      * x)) (e := (k2 : 𝕜) + 1 + -1) (r := (a + I.arctan (c * x)
      * b) ^ k2) k2 ((L.pow.ne_zero _ _ H7))
      (by ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, ])
  have hz2 : (a + I.arctan (c * x)⁻¹ * b) ^ (k1 - 1) = (a + I.arctan (c * x)⁻¹ * b) ^ k1
      * (a + I.arctan (c * x)⁻¹
      * b)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c
      * x)⁻¹) (e := (k1 : 𝕜) + -1) (r := (a + I.arctan (c * x)⁻¹ * b) ^ k1 * (a + I.arctan (c
      * x)⁻¹ * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c * x)⁻¹ = (a + I.arctan (c * x)⁻¹ * b) by ring, hz2])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c * x)⁻¹) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + I.arctan (c * x)⁻¹ * b) ^ k1 * (a + I.arctan (c * x)⁻¹
      * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.arctan (c * x)⁻¹ = (a + I.arctan (c * x)⁻¹ * b) by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn3 : (k2 : 𝕜) + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 1 1 1
      (by decide) Ho1' Hg1 (by push_cast; linear_combination (1) * h0))
      (fun Ho1' => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination (1) * (h0 - (1) * Ho1')))
  have hn4 : b * c * d * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * d * ((k2 : 𝕜) + 1) = b * c * d * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H4)) (hn3)
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨H6, hp3.1⟩, ⟨H8, H9⟩, hp6.1⟩, H11⟩, ⟨⟨⟨⟨⟨H6, hp3.1⟩, ⟨H8, H9⟩, hp2.1⟩, hn4⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H6 rfl, fun _ => FunctionHasDerivativeAt.arctan ac H9 rfl⟩, ?_⟩
  have hn6 : x ≠ 0 := fun h => H8 (by linear_combination c * h)
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H6)
  have hn7 : a + I.arctan (c * x)⁻¹ * b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx2 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H9)
  generalize I.arctan (c * x) = X1 at *
  generalize I.arctan (c * x)⁻¹ = X2 at *
  generalize (a + X1 * b) ^ k2 = X3 at *
  generalize (a + X2 * b) ^ k1 = X4 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : a + X2 * b = D2 at *
  generalize eD3 : 1 + (c * x)⁻¹ ^ 2 = D3 at *
  generalize eD4 : (k2 : 𝕜) + 1 = D4 at *
  generalize eD5 : d + c ^ 2 * d * x ^ 2 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
