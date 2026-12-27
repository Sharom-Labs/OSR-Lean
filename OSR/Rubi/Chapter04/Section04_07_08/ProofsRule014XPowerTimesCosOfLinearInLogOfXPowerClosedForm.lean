module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_07_08.Lemmas.LogarithmBranches
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Semantics
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MiscellaneousTrigonometric
import OSR.Toolkit.MonomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

noncomputable def rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment (s : String) : ℂ := if s="a" ∨ s="m" then 0 else if s="b" then Complex.I / 2 else 1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (e x)^m cos(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0 -/
def rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9134
  description := "∫ (e x)^m cos(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:12" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#12"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

/-- counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ. -/
theorem rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.conditions, c.Holds FieldInterpretation.complex rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment := by
    norm_num [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, div_pow, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment "x" u) rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, hu]
  have hc := (valid rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment guard _ source).2.continuousAt
  norm_num [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, div_pow, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := p.1 * Complex.cos (Complex.I / 2 * p.2) * (4 / 3) + Complex.I / 2 * p.1 * Complex.sin (Complex.I / 2 * p.2) * (4 / 3)
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  norm_num [Toolkit.I_div_two_mul_pi_mul_I,Section04_07_08.half_I_mul_neg_pi_mul_I, div_pow, Complex.I_sq, Complex.sin_pi_div_two, Complex.cos_pi_div_two] at eq
  exact Complex.I_ne_zero (by linear_combination (3/4:ℂ)*eq)

end

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase : CalculusRule := { rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate with
  id := rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.id ++ "PeriodicPhaseCase"
  conditions := rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.conditions ++ [Section04_07_08.conditionTrigOfLogHasNoMonodromy] }

theorem rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase_holds_complex_integer_exponents : rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.conditions rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.body rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.result
  intro env guards t hF
  have hc : ∀ g ∈ rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.conditions, g.Holds FieldInterpretation.complex env := fun g hg => guards g (by simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase, hg])
  have hg := guards Section04_07_08.conditionTrigOfLogHasNoMonodromy (by simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase])
  simp [Section04_07_08.conditionTrigOfLogHasNoMonodromy,Condition.Holds,Defined,eval,FieldInterpretation.complex] at hg
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_m] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hm1] at hw
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hk_n, e1, h2, hm1, hN0]
    grind
  · have hw := hF.self_of_nhds
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hm1] at hw
    have hpos : env "c" * t ^ j ≠ 0 := by
      rw [mul_ne_zero_iff]; tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        exact mul_ne_zero h'.1 h'.2
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hZ := Section04_07_08.mul_div_cancel_of_monomial_ne_zero _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w) rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Complex.cos (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W) + (((((env "b" * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Complex.sin (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(env "b"*env "d"))=1 := by
      rcases hg with h | h
      · exact Or.inl (by exact_mod_cast (h.symm.trans h_n).symm)
      · exact Or.inr h
    obtain ⟨hNd,hMd⟩ := Section04_07_08.hasDerivAt_sin_and_cos_of_log_monomial (env "a") (env "b") (env "c") (env "d") t j hpos guard
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.body = (env "e" * t) ^ k * Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) := by
      simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, hk_m, hk_n]
    rw [hEF, Section04_07_08.complex_zpow_add_one _ _ hY0]
    generalize Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = S
    generalize Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = C
    generalize (j : ℂ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * env "b" * env "d" * (j : ℂ) - S * (k : ℂ) - S)) * hZ + (C * Em) * hU

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.conditions rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.body rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1] at hw
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_n, e1, h2, hm1, hN0]
    exact ⟨fun h => hw.1 (by omega), hw.2.1, hw.2.2⟩
  · have hw := hF.self_of_nhds
    simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1] at hw
    have hpos : 0 < env "c" * t ^ j := by first | exact hw.2.2 | exact hw.2 | tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        first | exact h' | exact mul_ne_zero h'.1 h'.2 | tauto
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hL := Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ := Toolkit.mul_intCast_div_self_of_monomial_pos _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Real.cos (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W) + (((((env "b" * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Real.sin (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hT : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hL.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_cos _).comp t hT
    have hNd := (Real.hasDerivAt_sin _).comp t hT
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.body = (env "e" * t) ^ k * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      simp [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n]
    rw [hEF, Toolkit.real_zpow_succ_of _ _ hY0]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * env "b" * env "d" * (j : ℝ) - S * (k : ℝ) - S)) * hZ + (C * Em) * hU

end

section
open OSR OSR.Calculus

/-- integration.rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase_holds_real_integer_exponents : rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.conditions rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.body rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.result
  intro env hc t hF
  exact (show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.conditions rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.body rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate.result from rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

end OSR.Rubi
