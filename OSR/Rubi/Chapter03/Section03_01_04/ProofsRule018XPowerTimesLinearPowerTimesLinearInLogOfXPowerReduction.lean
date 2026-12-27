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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReductionCopy : CalculusRule where
  id := "integration.release4173_2_3_r18"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:18"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  conditions := [.int (.app2 .mul (.app2 .mul (.int (2)) (.app2 .add (.var "m") (.int (1)))) (.pow (.var "n") (.int (-1)))), .gt (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.pow (.var "n") (.int (-1)))) (.int (0)), .gt (.int (5)) (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.pow (.var "n") (.int (-1)))), .int (.var "n"), .or (.gt (.var "n") (.int (0))) (.gt (.var "n") (.var "m")), .or (.gt (.var "n") (.int (0))) (.gt (.int (0)) (.var "n")), .or (.gt (.app2 .add (.var "m") (.int (1))) (.var "n")) (.gt (.var "n") (.var "m")), .or (.gt (.app2 .add (.var "m") (.int (1))) (.var "n")) (.gt (.int (0)) (.var "n"))]
  independent := ["F", "a", "b", "c", "d", "m", "n"]
  priority := 2701
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#18", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[e, Add[q, 1]], 0] (numerically checked) -/
def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.var "b") (.var "n"))) (.app2 .mul (.app2 .mul (.var "b") (.var "m")) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q"]
  conditions := [.int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 9029
  description := "rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[e, Add[q, 1]], 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:12" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#12"

/-- rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8 with NeQ[Multiply[e, Add[q, 1]], 0] (numerically checked) -/
def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.var "b") (.var "n"))) (.app2 .mul (.app2 .mul (.var "b") (.var "m")) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q"]
  conditions := [.int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 9042
  description := "rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8 with NeQ[Multiply[e, Add[q, 1]], 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:8" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#8"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.4 #12** with `e (q + 1) ≠ 0`, `m > 0` and `q < -1`, over ℝ: integration by parts, from `x (n/x) = n`. -/
theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgm := hc (.gt (.var "m") (.int 0)) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
  have hgq := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn] at h
  have hm : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hq : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk : 0 < k := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgm
    rw [hm] at hgm; exact_mod_cast hgm
  have hl : l < -1 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
    rw [hq] at hgq; exact_mod_cast hgq
  have e1 : intValue? (env "m" + -1 * 1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have e1' : intValue? (env "m" + -1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body →
      (env "d" + env "e" * w) ≠ 0 ∧ (j < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn] at h
    first | exact ⟨h.1.2 (by omega), h.2.1, h.2.2⟩ | exact ⟨h.1.2 (by omega), h.2⟩
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkn, e1, e1', e2]
    first
      | exact ⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩
      | exact ⟨⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩, hW'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkn, e2, hm1]
    first
      | exact ⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩
      | exact ⟨⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩, hW'⟩
  · simp only [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hD0, -, hc0⟩ := ht
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - 1) * (env "d" + env "e" * t) ^ (l + 1) * (env "a" * env "m" + env "b" * env "n" + env "b" * env "m" * Real.log (env "c" * t ^ j))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, e1, e1', e2]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkn]
    set u := (env "e" * (env "q" + 1))⁻¹ with hu_def
    have hU : env "e" * (env "q" + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result) =
        fun w => (env "f" * w) ^ k * (env "d" + env "e" * w) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * u + -1 * env "f" * u * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkn, e2, hm1, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ k) ((k : ℝ) * (env "f" * t) ^ (k - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr hk.le)) ((hasDerivAt_id' t).const_mul (env "f"))
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ (Or.inl hD0)) hlin
    refine ((((hFd.mul hDd).mul hd1).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    have hFk : (env "f" * t) ^ k = (env "f" * t) ^ (k - 1) * (env "f" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hFk, Toolkit.zpow_add_one_of _ _ (Or.inl hD0)]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "f" * t) ^ (k - 1) = Z
    generalize (env "d" + env "e" * t) ^ l = V
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u
    simp only [hm, hq, hn] at hU ⊢
    push_cast
    linear_combination (Z * env "f" * t * V * (env "a" + env "b" * Lg)) * hU + (Z * env "f" * V * (env "d" + env "e" * t) * env "b" * u) * htX

/-- **3.1.5 #8** with `e (q + 1) ≠ 0`, `m > 0` and `q < -1`, over ℝ: integration by parts, from `x (n/x) = n`. -/
theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate_holds_real_integer_exponents : rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.conditions rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.body
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.result rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgm := hc (.gt (.var "m") (.int 0)) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate])
  have hgq := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn] at h
  have hm : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hq : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk : 0 < k := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgm
    rw [hm] at hgm; exact_mod_cast hgm
  have hl : l < -1 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
    rw [hq] at hgq; exact_mod_cast hgq
  have e1 : intValue? (env "m" + -1 * 1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have e1' : intValue? (env "m" + -1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.body →
      (env "d" + env "e" * w) ≠ 0 ∧ (j < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn] at h
    first | exact ⟨h.1.2 (by omega), h.2.1, h.2.2⟩ | exact ⟨h.1.2 (by omega), h.2⟩
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkn, e1, e1', e2]
    first
      | exact ⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩
      | exact ⟨⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩, hW'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkn, e2, hm1]
    first
      | exact ⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩
      | exact ⟨⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩, hW'⟩
  · simp only [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hD0, -, hc0⟩ := ht
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - 1) * (env "d" + env "e" * t) ^ (l + 1) * (env "a" * env "m" + env "b" * env "n" + env "b" * env "m" * Real.log (env "c" * t ^ j))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, e1, e1', e2]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkn]
    set u := (env "e" * (env "q" + 1))⁻¹ with hu_def
    have hU : env "e" * (env "q" + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.result) =
        fun w => (env "f" * w) ^ k * (env "d" + env "e" * w) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * u + -1 * env "f" * u * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkn, e2, hm1, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ k) ((k : ℝ) * (env "f" * t) ^ (k - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr hk.le)) ((hasDerivAt_id' t).const_mul (env "f"))
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ (Or.inl hD0)) hlin
    refine ((((hFd.mul hDd).mul hd1).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    have hFk : (env "f" * t) ^ k = (env "f" * t) ^ (k - 1) * (env "f" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hFk, Toolkit.zpow_add_one_of _ _ (Or.inl hD0)]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "f" * t) ^ (k - 1) = Z
    generalize (env "d" + env "e" * t) ^ l = V
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u
    simp only [hm, hq, hn] at hU ⊢
    push_cast
    linear_combination (Z * env "f" * t * V * (env "a" + env "b" * Lg)) * hU + (Z * env "f" * V * (env "d" + env "e" * t) * env "b" * u) * htX

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.4 #12: lowering `m` by 1 and raising `q` by 1. -/
theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hi1, hl1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v)
    hd2.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t = z2 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real : rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 3.1.5 #8: lowering `m` by 1 and raising `q` by 1. -/
theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.conditions
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.body rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.result
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hi1, hl1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v)
    hd2.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t = z2 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate_holds_real : rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
