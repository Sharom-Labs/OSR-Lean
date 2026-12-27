module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_07_08.Lemmas.LogarithmBranches
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MiscellaneousTrigonometric
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

theorem Section04_07_08.eventually_ne_zero_of_continuousAt {f : ℂ → ℂ} {t : ℂ} (hc : ContinuousAt f t) (h : f t ≠ 0) :
    ∀ᶠ w in 𝓝 t, f w ≠ 0 := hc.eventually_ne h

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

theorem Section04_07_08.ne_zero_of_re_ne_zero (x : ℂ) (h : x.re ≠ 0) : x ≠ 0 := by
  intro hz
  exact h (by simp [hz])

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

noncomputable def rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment (s : String) : ℂ := if s="a" ∨ s="m" then 0 else if s="b" then Complex.I / 2 else 1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (e x)^m sin(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0 -/
def rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9133
  description := "∫ (e x)^m sin(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:11" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#11"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

/-- counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ. -/
theorem rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.conditions, c.Holds FieldInterpretation.complex rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment := by
    norm_num [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, div_pow, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment "x" u) rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, hu]
  have hc := (valid rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment guard _ source).2.continuousAt
  norm_num [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.sampleAssignment, div_pow, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := p.1 * Complex.sin (Complex.I / 2 * p.2) * (4 / 3) + -(Complex.I / 2 * p.1 * Complex.cos (Complex.I / 2 * p.2) * (4 / 3))
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  norm_num [Toolkit.I_div_two_mul_pi_mul_I,Section04_07_08.half_I_mul_neg_pi_mul_I, div_pow, Complex.I_sq, Complex.sin_pi_div_two, Complex.cos_pi_div_two] at eq

end

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase : CalculusRule := { rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate with
  id := rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.id ++ "PeriodicPhaseCase"
  conditions := rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.conditions ++ [Section04_07_08.conditionTrigOfLogHasNoMonodromy] }

theorem rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase_holds_complex_integer_exponents : rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.conditions rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.body rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.result
  intro env guards t hF
  have hc : ∀ g ∈ rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.conditions, g.Holds FieldInterpretation.complex env := fun g hg => guards g (by simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase, hg])
  have hg := guards Section04_07_08.conditionTrigOfLogHasNoMonodromy (by simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase])
  simp [Section04_07_08.conditionTrigOfLogHasNoMonodromy,Condition.Holds,Defined,eval,FieldInterpretation.complex] at hg
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_m] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hm1] at hw
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hk_n, e1, h2, hm1, hN0]
    grind
  · have hw := hF.self_of_nhds
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hm1] at hw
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
    have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w) rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Complex.sin (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W) + (((((((-1) * env "b") * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Complex.cos (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(env "b"*env "d"))=1 := by
      rcases hg with h | h
      · exact Or.inl (by exact_mod_cast (h.symm.trans h_n).symm)
      · exact Or.inr h
    obtain ⟨hMd,hNd⟩ := Section04_07_08.hasDerivAt_sin_and_cos_of_log_monomial (env "a") (env "b") (env "c") (env "d") t j hpos guard
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.body = (env "e" * t) ^ k * Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) := by
      simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, hk_m, hk_n]
    rw [hEF, Section04_07_08.complex_zpow_add_one _ _ hY0]
    generalize Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = S
    generalize Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = C
    generalize (j : ℂ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * (k : ℂ) + C + S * env "b" * env "d" * (j : ℂ))) * hZ + (Em * S) * hU

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.conditions rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.body rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1] at hw
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_n, e1, h2, hm1, hN0]
    exact ⟨fun h => hw.1 (by omega), hw.2.1, hw.2.2⟩
  · have hw := hF.self_of_nhds
    simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1] at hw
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
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Real.sin (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W) + (((((((-1) * env "b") * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Real.cos (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hT : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hL.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_sin _).comp t hT
    have hNd := (Real.hasDerivAt_cos _).comp t hT
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.body = (env "e" * t) ^ k * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      simp [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n]
    rw [hEF, Toolkit.real_zpow_succ_of _ _ hY0]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * (k : ℝ) + C + S * env "b" * env "d" * (j : ℝ))) * hZ + (Em * S) * hU

end

section
open OSR OSR.Calculus

/-- integration.rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase_holds_real_integer_exponents : rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.conditions rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.body rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegeneratePeriodicPhaseCase.result
  intro env hc t hF
  exact (show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.conditions rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.body rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate.result from rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

/-! Substitutions `y = c x ^ n` and `y = ln (c x ^ n)` with a factor -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

end

end OSR.Rubi
