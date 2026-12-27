module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction with NeQ[Multiply[2, d, f, Add[q, 1]], 0]; NeQ[Multiply[2, d, Add[q, 1]], 0] (numerically checked) -/
def rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3))) (.app2 .mul (.var "b") (.var "n"))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3))) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q"]
  conditions := [.int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 9018
  description := "rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction with NeQ[Multiply[2, d, f, Add[q, 1]], 0]; NeQ[Multiply[2, d, Add[q, 1]], 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:13" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#13"

/-- rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05 with NeQ[Multiply[2, d, f, Add[q, 1]], 0]; NeQ[Multiply[2, d, Add[q, 1]], 0] (numerically checked) -/
def rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3))) (.app2 .mul (.var "b") (.var "n"))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3))) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q"]
  conditions := [.int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 9058
  description := "rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05 with NeQ[Multiply[2, d, f, Add[q, 1]], 0]; NeQ[Multiply[2, d, Add[q, 1]], 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:9" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.4 #13** with `2 d f (q + 1) ≠ 0`, `m < 0` and `q < -1`, over ℝ: integration by parts. -/
theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body
    rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : (2 * env "d" * env "f" * (env "q" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : (2 * env "d" * (env "q" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgq := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
  have hgm := hc (.gt (.int 0) (.var "m")) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  have h_q : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hl : l < -1 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
    rw [h_q] at hgq; exact_mod_cast hgq
  have hk : k < 0 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgm
    rw [h_m] at hgm; exact_mod_cast hgm
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body →
      ¬env "f" = 0 ∧ ¬w = 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 ∧ (j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn, h2] at h
    exact ⟨(h.1.1 hk).1, (h.1.1 hk).2, h.1.2 (by omega), h.2.1, h.2.2⟩
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hf, hw0, h1, h3, h4⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, hkn, e2, h2]
    exact ⟨⟨fun _ => ⟨hf, hw0⟩, fun _ => h1⟩, h3, h4⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hf, hw0, h1, h3, h4⟩ := hD w hw
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkn, h2, hm1]
    exact ⟨⟨⟨⟨fun _ => ⟨hf, hw0⟩, fun _ => h1⟩, h3, h4⟩, by simpa using hW1'⟩, by simpa using hW2'⟩
  · simp only [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hf0, ht0, hQ0, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + env "e" * t ^ 2) ^ (l + 1) * (env "a" * (env "m" + 2 * env "q" + 3) + env "b" * env "n" + env "b" * (env "m" + 2 * env "q" + 3) * Real.log (env "c" * t ^ j))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, e2, hkn, h2]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ 2) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkn, h2]
    set u1 := (2 * env "d" * env "f" * (env "q" + 1))⁻¹ with hu1_def
    set u2 := (2 * env "d" * (env "q" + 1))⁻¹ with hu2_def
    have hU1 : (2 * env "d" * env "f" * (env "q" + 1)) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (2 * env "d" * (env "q" + 1)) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => -1 * (env "f" * w) ^ (k + 1) * (env "d" + env "e" * w ^ 2) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * u1 + u2 * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkn, h2, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hF0 : (env "f" * t) ≠ 0 := mul_ne_zero hf0 ht0
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; ring1)
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "f" * t) ^ (k + 1 - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hF0)) ((hasDerivAt_id' t).const_mul (env "f"))
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ (Or.inl hQ0)) hQd
    refine (((((hFd.const_mul (-1)).mul hQp).mul hd1).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    rw [Toolkit.zpow_add_one_of _ _ (Or.inl hF0), Toolkit.zpow_add_one_of _ _ (Or.inl hQ0)]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "f" * t) ^ k = P
    generalize (env "d" + env "e" * t ^ 2) ^ l = V
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u1 u2
    simp only [h_m, h_q, h_n] at hU1 hU2 ⊢
    push_cast
    linear_combination (P * V * (env "a" + env "b" * Lg) + (P * V * (env "a" + env "b" * Lg) * (((k : ℝ) + 1) * (env "d" + env "e" * t ^ 2) + 2 * ((l : ℝ) + 1) * env "e" * t ^ 2) + P * V * (env "d" + env "e" * t ^ 2) * env "b" * (j : ℝ)) * env "f" * u1) * hU2 -
      ((P * V * (env "a" + env "b" * Lg) * (((k : ℝ) + 1) * (env "d" + env "e" * t ^ 2) + 2 * ((l : ℝ) + 1) * env "e" * t ^ 2) + P * V * (env "d" + env "e" * t ^ 2) * env "b" * (j : ℝ)) * u2) * hU1 -
      (P * V * (env "d" + env "e" * t ^ 2) * env "b" * u1 * env "f") * htX

/-- **3.1.5 #9** with `2 d f (q + 1) ≠ 0`, `m < 0` and `q < -1`, over ℝ: integration by parts. -/
theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate_holds_real_integer_exponents : rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.conditions rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.body
    rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.result rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : (2 * env "d" * env "f" * (env "q" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : (2 * env "d" * (env "q" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgq := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate])
  have hgm := hc (.gt (.int 0) (.var "m")) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  have h_q : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hl : l < -1 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
    rw [h_q] at hgq; exact_mod_cast hgq
  have hk : k < 0 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgm
    rw [h_m] at hgm; exact_mod_cast hgm
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.body →
      ¬env "f" = 0 ∧ ¬w = 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 ∧ (j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn, h2] at h
    exact ⟨(h.1.1 hk).1, (h.1.1 hk).2, h.1.2 (by omega), h.2.1, h.2.2⟩
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hf, hw0, h1, h3, h4⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, hkn, e2, h2]
    exact ⟨⟨fun _ => ⟨hf, hw0⟩, fun _ => h1⟩, h3, h4⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hf, hw0, h1, h3, h4⟩ := hD w hw
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkn, h2, hm1]
    exact ⟨⟨⟨⟨fun _ => ⟨hf, hw0⟩, fun _ => h1⟩, h3, h4⟩, by simpa using hW1'⟩, by simpa using hW2'⟩
  · simp only [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hf0, ht0, hQ0, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + env "e" * t ^ 2) ^ (l + 1) * (env "a" * (env "m" + 2 * env "q" + 3) + env "b" * env "n" + env "b" * (env "m" + 2 * env "q" + 3) * Real.log (env "c" * t ^ j))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, e2, hkn, h2]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ 2) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkn, h2]
    set u1 := (2 * env "d" * env "f" * (env "q" + 1))⁻¹ with hu1_def
    set u2 := (2 * env "d" * (env "q" + 1))⁻¹ with hu2_def
    have hU1 : (2 * env "d" * env "f" * (env "q" + 1)) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (2 * env "d" * (env "q" + 1)) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.result) =
        fun w => -1 * (env "f" * w) ^ (k + 1) * (env "d" + env "e" * w ^ 2) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * u1 + u2 * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkn, h2, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hF0 : (env "f" * t) ≠ 0 := mul_ne_zero hf0 ht0
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; ring1)
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "f" * t) ^ (k + 1 - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hF0)) ((hasDerivAt_id' t).const_mul (env "f"))
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ (Or.inl hQ0)) hQd
    refine (((((hFd.const_mul (-1)).mul hQp).mul hd1).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    rw [Toolkit.zpow_add_one_of _ _ (Or.inl hF0), Toolkit.zpow_add_one_of _ _ (Or.inl hQ0)]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "f" * t) ^ k = P
    generalize (env "d" + env "e" * t ^ 2) ^ l = V
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u1 u2
    simp only [h_m, h_q, h_n] at hU1 hU2 ⊢
    push_cast
    linear_combination (P * V * (env "a" + env "b" * Lg) + (P * V * (env "a" + env "b" * Lg) * (((k : ℝ) + 1) * (env "d" + env "e" * t ^ 2) + 2 * ((l : ℝ) + 1) * env "e" * t ^ 2) + P * V * (env "d" + env "e" * t ^ 2) * env "b" * (j : ℝ)) * env "f" * u1) * hU2 -
      ((P * V * (env "a" + env "b" * Lg) * (((k : ℝ) + 1) * (env "d" + env "e" * t ^ 2) + 2 * ((l : ℝ) + 1) * env "e" * t ^ 2) + P * V * (env "d" + env "e" * t ^ 2) * env "b" * (j : ℝ)) * u2) * hU1 -
      (P * V * (env "d" + env "e" * t ^ 2) * env "b" * u1 * env "f") * htX

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.4 #13: raising `q` by 1. -/
theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 3.1.5 #9: raising `q` by 1. -/
theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.conditions
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.body rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.result
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate_holds_real : rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
