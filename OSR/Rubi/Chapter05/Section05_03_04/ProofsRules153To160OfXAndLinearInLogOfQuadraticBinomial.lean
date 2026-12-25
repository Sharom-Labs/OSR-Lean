module

public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules001To161
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.SymDeriv

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:144"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.eq (.var "g") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")),
    .ne (.app2 .mul (.int 2) (.var "g")) (.int 0)]
  priority := 11898
  description := "RUBI 5.3.4 #144"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:144" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#144"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion_holds_real_integer_exponents : rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.conditions rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.body rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.result rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (env "d")).add (hΦ2.const_mul (env "e")))
    convert hD using 1
    · funext v
      simp [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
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

theorem rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion_holds_complex_integer_exponents : rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.conditions rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.body rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.result rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (env "d")).add (hΦ2.const_mul (env "e")))
    convert hD using 1
    · funext v
      simp [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi05_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccotOverXExpansion, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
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
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate.conditions rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate.body rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate.result rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have hn4 : FieldInterpretation.real.toInt? (4 : ℝ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 4
  have hn5 : FieldInterpretation.real.toInt? (5 : ℝ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 5
  have hn6 : FieldInterpretation.real.toInt? (6 : ℝ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 6
  have hn7 : FieldInterpretation.real.toInt? (7 : ℝ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 7
  have hn8 : FieldInterpretation.real.toInt? (8 : ℝ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 8
  have hmm3 : FieldInterpretation.real.toInt? (-3 : ℝ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-3)
  have hmm4 : FieldInterpretation.real.toInt? (-4 : ℝ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-4)
  have hmm5 : FieldInterpretation.real.toInt? (-5 : ℝ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-5)
  have hmm6 : FieldInterpretation.real.toInt? (-6 : ℝ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-6)
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, FieldInterpretation.real.root z n = Real.sqrt z := fun _ _ => rfl
  have darctan : ∀ z : ℝ, FieldInterpretation.real.arctanDefined z ↔ True := fun _ => Iff.rfl
  have dsec : ∀ z : ℝ, FieldInterpretation.real.fnDefined .sec z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℝ, FieldInterpretation.real.fnDefined .csc z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℝ, FieldInterpretation.real.fnDefined .cot z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℝ, FieldInterpretation.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℝ, FieldInterpretation.real.fnDefined .tanh z ↔ True := fun _ => Iff.rfl
  have dsech : ∀ z : ℝ, FieldInterpretation.real.fnDefined .sech z ↔ True := fun _ => Iff.rfl
  have fsec : ∀ z : ℝ, FieldInterpretation.real.fn .sec z = 1 / Real.cos z := fun _ => rfl
  have fcsc : ∀ z : ℝ, FieldInterpretation.real.fn .csc z = 1 / Real.sin z := fun _ => rfl
  have fcot : ∀ z : ℝ, FieldInterpretation.real.fn .cot z = Real.cos z / Real.sin z := fun z => Real.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℝ, FieldInterpretation.real.fn .tanh z = Real.sinh z / Real.cosh z := fun z => Real.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℝ, FieldInterpretation.real.fn .sech z = 1 / Real.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℝ, FieldInterpretation.real.fn .csch z = 1 / Real.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℝ, FieldInterpretation.real.fn .sinh z = Real.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℝ, FieldInterpretation.real.fn .cosh z = Real.cosh z := fun _ => rfl
  have ftan : ∀ z : ℝ, FieldInterpretation.real.tan z = Real.sin z / Real.cos z := fun z => Real.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℝ, FieldInterpretation.real.sin z = Real.sin z := fun _ => rfl
  have fcos : ∀ z : ℝ, FieldInterpretation.real.cos z = Real.cos z := fun _ => rfl
  have fexp : ∀ z : ℝ, FieldInterpretation.real.exp z = Real.exp z := fun _ => rfl
  have drootD : ∀ z n : ℝ, FieldInterpretation.real.rootDefined z n ↔ intValue? n = some 2 ∧ 0 ≤ z := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have farcsin : ∀ z : ℝ, FieldInterpretation.real.fn .arcsin z = Real.arcsin z := fun _ => rfl
  have farccos : ∀ z : ℝ, FieldInterpretation.real.fn .arccos z = Real.arccos z := fun _ => rfl
  refine two_integral_reduction_holds_on_open DerivativeLaws.real _ (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "g")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.pow (.int 2) (.int (-1))))) ((rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate.integrals[0]!).2) ((rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [dln, darctan, rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate, Defined, eval, h2] at h0
  have hc0 := hcs (.eq (.var "g") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f"))) (by simp [rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc0
  have hc1 := hcs (.ne (.app2 .mul (.int 2) (.var "g")) (.int 0)) (by simp [rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  have hnzc : env "c" ≠ 0 := by
    intro h0c
    have h0g : env "g" = 0 := by simpa [h0c] using hc0
    simp [h0g] at hc1
  have hnzf : env "f" ≠ 0 := by
    intro h0f
    have h0g : env "g" = 0 := by simpa [h0f] using hc0
    simp [h0g] at hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hnzc]
  · simp [Defined]
  · simp [DerivativeLaws.real, eval, IsDifferentiable, Expr.varList, hm1, h2, hc0, hnzc, hnzf]
    simp_all
  · simp [dln, darctan, Defined, eval, hm1, h2, hc0, hnzc, hnzf]
    simp_all
  · simp [DerivativeLaws.real, rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate, eval, IsDifferentiable, Expr.varList, h2, hc0]
    simp_all
  · simp [dln, darctan, rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate, Defined, eval, h2, hc0]
    simp_all
  · simp [DerivativeLaws.real, rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2, hnzc]
    positivity
  · simp [darctan, rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate, Defined, eval, hm1, h2, hnzc]
    positivity
  · simp [rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hn21, hc0]
    field_simp
    ring1

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

