module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_01Version4_16.StatedVersion4_16Rules001To177
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.1List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.eq (.var "p") (.int 1)) (.int (.var "m")),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18323
  description := "RUBI 7.3.1 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:7" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#7"

/-- integration.rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.eq (.var "p") (.int 1)) (.int (.var "m")),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18353
  description := "RUBI 7.3.1 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:8" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#8"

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

theorem rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction_holds_real_integer_exponents : rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.conditions rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.body rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.result rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.integrals
  intro env hc t hF
  rcases hk : intValue? (env "n") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction, Defined, eval, FieldInterpretation.real, hk] at h
  have h_n : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk
  have e2 : intValue? (2 * env "n") = some (2 * k) := (intValue?_eq_some_iff _ _).2 (by rw [h_n]; push_cast; ring)
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hsq : ∀ w : ℝ, w ^ (2 * k) = (w ^ k) ^ 2 := fun w => by rw [mul_comm, zpow_mul]; norm_cast
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.body → (k < 0 → w ≠ 0) ∧ -1 < (env "c" * w ^ k) ∧ (env "c" * w ^ k) < 1 := by
    intro w h
    simp [rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction, Defined, eval, FieldInterpretation.real, hk] at h
    first | exact h | tauto
  have hDnz : ∀ w, -1 < (env "c" * w ^ k) → (env "c" * w ^ k) < 1 → (1 - (env "c" * w ^ k) ^ 2) ≠ 0 := by
    intro w h1 h2; nlinarith
  obtain ⟨hw0, hd1, hd2⟩ := hBody t hF.self_of_nhds
  have hor : t ≠ 0 ∨ 0 ≤ k := by
    by_cases h : k < 0
    · exact Or.inl (hw0 h)
    · exact Or.inr (by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk, e2, i2, im1, hsq]
    have hA1 := hb.1
    have hA2 : 2 * k < 0 → ¬ w = 0 := fun h => hb.1 (by omega)
    have hDw : (1 - (env "c" * w ^ k) ^ 2) ≠ 0 := hDnz w hb.2.1 hb.2.2
    refine ⟨hA1, ?_⟩
    try refine ⟨⟨hA1, hA2⟩, ?_⟩
    try refine ⟨hA2, ?_⟩
    intro h0; apply hDw; linear_combination h0
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk]
    first | done | tauto
  · simp only [rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t ^ k * (1 - (env "c" * t ^ k) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk, e2, i2, im1, hsq]
      first | ring1 | (left; ring1) | trivial | simp
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.integrals.map (·.1)) Φ "x" w) rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.result) =
        fun w => w * Real.artanh (env "c" * w ^ k) + -1 * env "c" * env "n" * Φ "I1" w := by
      funext w; simp [rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.body = Real.artanh (env "c" * t ^ k) := by
      simp [rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction, eval, FieldInterpretation.real, hk]
    rw [hfun, hEF]
    have hu : HasDerivAt (fun w => (env "c" * w ^ k)) (env "c" * ((k : ℝ) * t ^ (k - 1))) t := by
      simpa using (((hasDerivAt_zpow k t hor).const_mul (env "c")))
    have hA := (Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hu
    refine (((hasDerivAt_id t).mul hA).add (hΦ'.const_mul _)).congr_deriv ?_
    have tk := Toolkit.int_mul_zpow_pred t k
    rw [h_n]
    simp only [id, one_mul, Function.comp_def]
    generalize (1 - (env "c" * t ^ k) ^ 2)⁻¹ = Q
    linear_combination (env "c" * Q) * tk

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate_holds_real_integer_exponents : rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.conditions rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.body
    rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.result rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.integrals
  intro env hc t hF
  have hW : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hd, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hj1' : j + 1 < 0 → j < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.body →
      (j < 0 → env "d" * w ≠ 0) ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0] at h
    refine ⟨?_, ?_⟩
    · simp only [ne_eq, mul_eq_zero, not_or]; tauto
    · tauto
  obtain ⟨hd0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hdw, hw1, hw2⟩ := hD w hw
    have hdw' : j + 1 < 0 → env "d" * w ≠ 0 := fun h => hdw (hj1' h)
    have hq := Section07_03.one_sub_mul_sq_ne_zero hw1 hw2
    simp only [ne_eq, mul_eq_zero, not_or] at hdw'
    simp [Defined, eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1', hw1, hw2,
      sub_eq_add_neg] at hq ⊢
    tauto
  · filter_upwards [hF] with w hw
    obtain ⟨hdw, hw1, hw2⟩ := hD w hw
    have hdw' : j + 1 < 0 → env "d" * w ≠ 0 := fun h => hdw (hj1' h)
    simp only [ne_eq, mul_eq_zero, not_or] at hdw'
    simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, hd, hm1, hk0,
      hw1, hw2]
    tauto
  · simp only [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
        (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.result) =
        fun w => (env "d" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k * (env "d" * (env "m" + 1))⁻¹ +
          -env "b" * env "c" * env "p" * (env "d" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.body =
        (env "d" * t) ^ j * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k := by
      simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkp]
    rw [hfun, hEF]
    have hA := ((Section07_03.hasDerivAt_artanh_mul h1 h2).const_mul (env "b")).const_add (env "a")
    have hor : env "d" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hd0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t ((hasDerivAt_id' t).const_mul (env "d"))
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "p" := hp.symm
    rw [hjr, hkr]
    have hD' := Section07_03.one_sub_mul_sq_ne_zero h1 h2
    have hD'' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD'
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = R1
    generalize (env "d" * t) ^ j = P
    generalize (env "d" * t) ^ (j + 1) = P1
    field_simp
    ring

theorem rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate_holds_real_integer_exponents : rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.conditions rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.body
    rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.result rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.integrals
  intro env hc t hF
  have hW : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hd, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hj1' : j + 1 < 0 → j < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.body →
      (j < 0 → env "d" * w ≠ 0) ∧ (env "c" ≠ 0 ∧ w ≠ 0) ∧
        (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one] at h
    refine ⟨?_, ?_, ?_⟩
    · simp only [ne_eq, mul_eq_zero, not_or]; tauto
    · tauto
    · tauto
  obtain ⟨hd0, ⟨hcz, ht0⟩, hc1, hc2⟩ := hD t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hdw, ⟨hcw, hw0⟩, hw1, hw2⟩ := hD w hw
    have hdw' : j + 1 < 0 → env "d" * w ≠ 0 := fun h => hdw (hj1' h)
    have hq := Section07_03.one_sub_mul_sq_ne_zero_of_inv_lt_one (mul_ne_zero hcw hw0) (by rw [mul_inv_rev]; exact hw1)
      (by rw [mul_inv_rev]; exact hw2)
    simp only [ne_eq, mul_eq_zero, not_or] at hdw'
    simp [Defined, eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1', hw1, hw2, hcw, hw0,
      sub_eq_add_neg] at hq ⊢
    tauto
  · filter_upwards [hF] with w hw
    obtain ⟨-, ⟨hcw, hw0⟩, hw1, hw2⟩ := hD w hw
    simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, hd, hm1, hk0,
      hw1, hw2, hcw, hw0]
  · simp only [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) *
        (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.result) =
        fun w => (env "d" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ k * (env "d" * (env "m" + 1))⁻¹ +
          -env "b" * env "c" * env "p" * (env "d" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.body =
        (env "d" * t) ^ j * (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k := by
      simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hA := ((Section07_03.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hor : env "d" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hd0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t ((hasDerivAt_id' t).const_mul (env "d"))
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "p" := hp.symm
    rw [hjr, hkr]
    have hD' := Section07_03.one_sub_mul_sq_ne_zero_of_inv_lt_one hct h1 h2
    have hD'' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD'
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k = R1
    generalize (env "d" * t) ^ j = P
    generalize (env "d" * t) ^ (j + 1) = P1
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #168: rewriting as another integral. -/
theorem rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.conditions
      rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.body rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.result
      rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.integrals := by
  intro env _ t hF
  simp [rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => c * P.pow v n)
    (ic.hasDerivAt_arctanh _ hbb.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize I.fn UnaryOperation.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2) ^ 2) = 1 + (-(c ^ 2 * W2 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  field_simp
  grind

theorem rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction_holds_real : rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.HoldsForAllExponents .real :=
  rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction_holds_complex : rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_01Version4_16Rule168ArctanhOfXPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

/-- 7.3.1 #7: raising `m` by 1 and lowering `p` by 1. -/
theorem rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.conditions
      rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.body rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.result
      rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, -, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbi] with x hba hbb hbc hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate_holds_real : rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate_holds_off_all_cuts : rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

theorem rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate_holds_complex : rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate_holds_off_all_cuts

/-- 7.3.1 #8: raising `m` by 1 and lowering `p` by 1. -/
theorem rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.conditions
      rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.body rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.result
      rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, -, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p / (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z1 = z6 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz6
  grind

theorem rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate_holds_real : rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate_holds_off_all_cuts : rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

theorem rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate_holds_complex : rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #2: lowering `p` by 1. -/
theorem rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction.conditions
      rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction.body rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction.result
      rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbi] with x hba hbb hbc hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p / (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbi hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  field_simp
  subst hz5
  grind

theorem rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction_holds_real : rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction.HoldsForAllExponents .real :=
  rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction_holds_complex : rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_01Version4_16Rule002PowerOfLinearInArccothReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex StrictOrderLaws.complex

/-- 7.3.1 #169: rewriting as another integral. -/
theorem rubi07_03_01Version4_16Rule169ArccothOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule169ArccothOfXPowerReduction.conditions
      rubi07_03_01Version4_16Rule169ArccothOfXPowerReduction.body rubi07_03_01Version4_16Rule169ArccothOfXPowerReduction.result
      rubi07_03_01Version4_16Rule169ArccothOfXPowerReduction.integrals := by
  intro env _ t hF
  simp [rubi07_03_01Version4_16Rule169ArccothOfXPowerReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => (c * P.pow v n)⁻¹)
    (ic.hasDerivAt_arctanh _ hbc.self_of_nhds) (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_inv (by grind)))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W2 ^ 2))) * (-((c * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W2 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  field_simp
  grind

theorem rubi07_03_01Version4_16Rule169ArccothOfXPowerReduction_holds_real : rubi07_03_01Version4_16Rule169ArccothOfXPowerReduction.HoldsForAllExponents .real :=
  rubi07_03_01Version4_16Rule169ArccothOfXPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_01Version4_16Rule169ArccothOfXPowerReduction_holds_complex : rubi07_03_01Version4_16Rule169ArccothOfXPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_01Version4_16Rule169ArccothOfXPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_01Version4_16Rule174XPowerTimesLinearInArctanhOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule174XPowerTimesLinearInArctanhOfXPowerReduction.conditions rubi07_03_01Version4_16Rule174XPowerTimesLinearInArctanhOfXPowerReduction.body rubi07_03_01Version4_16Rule174XPowerTimesLinearInArctanhOfXPowerReduction.result
        rubi07_03_01Version4_16Rule174XPowerTimesLinearInArctanhOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_01Version4_16Rule174XPowerTimesLinearInArctanhOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_01Version4_16Rule174XPowerTimesLinearInArctanhOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * x) (e := variableM + 1) (r := P.pow (d * x) variableM * (d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * x) (e := variableM + 1 + -1) (r := P.pow (d * x) variableM) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : P.pow x n * variableC - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * variableC) - 1) * h)
  have hn2 : P.pow x n * variableC + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * variableC) + 1) * h)
  have hn3 : 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : variableM + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : d * (variableM + 1) ≠ 0 := by
    rw [show d * (variableM + 1) = d * (variableM + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, H8, H9⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(variableC * P.pow x n) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * P.pow x n) ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn7 : variableM + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = 1 + -(variableC * P.pow x n) ^ 2 by ring]
  generalize P.pow (d * x) variableM = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (variableC * X2) = X3 at *
  generalize eD1 : 1 + -(variableC * X2) ^ 2 = D1 at *
  generalize eD2 : variableM + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_03_01Version4_16Rule174XPowerTimesLinearInArctanhOfXPowerReduction_holds_real : rubi07_03_01Version4_16Rule174XPowerTimesLinearInArctanhOfXPowerReduction.HoldsForAllExponents .real :=
    rubi07_03_01Version4_16Rule174XPowerTimesLinearInArctanhOfXPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_01Version4_16Rule174XPowerTimesLinearInArctanhOfXPowerReduction_holds_complex : rubi07_03_01Version4_16Rule174XPowerTimesLinearInArctanhOfXPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_01Version4_16Rule174XPowerTimesLinearInArctanhOfXPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_01Version4_16Rule175XPowerTimesLinearInArccothOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_01Version4_16Rule175XPowerTimesLinearInArccothOfXPowerReduction.conditions rubi07_03_01Version4_16Rule175XPowerTimesLinearInArccothOfXPowerReduction.body rubi07_03_01Version4_16Rule175XPowerTimesLinearInArccothOfXPowerReduction.result
        rubi07_03_01Version4_16Rule175XPowerTimesLinearInArccothOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_01Version4_16Rule175XPowerTimesLinearInArccothOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_01Version4_16Rule175XPowerTimesLinearInArccothOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d * x) (e := variableM + 1) (r := P.pow (d * x) variableM * (d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * x) (e := variableM + 1 + -1) (r := P.pow (d * x) variableM) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hn1 : P.pow x n * variableC - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (variableC * P.pow x n)⁻¹ ^ 2 = (P.pow x n * variableC - 1) * ((P.pow x n
        * variableC + 1) / (P.pow x n ^ 2 * variableC ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn2 : P.pow x n * variableC + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (variableC * P.pow x n)⁻¹ ^ 2 = (P.pow x n * variableC + 1) * ((P.pow x n
        * variableC - 1) / (P.pow x n ^ 2 * variableC ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn3 : 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : variableM + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : d * (variableM + 1) ≠ 0 := by
    rw [show d * (variableM + 1) = d * (variableM + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, ⟨H8, H9⟩, H10⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H10 rfl⟩, ?_⟩
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(variableC * P.pow x n)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * P.pow x n)⁻¹ ^ 2 = ((P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1)) / (P.pow x n ^ 2 * variableC ^ 2) by (generalize P.pow x n = X2 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (hn2)) (mul_ne_zero (pow_ne_zero _ (L.pow_ne H8))
        (pow_ne_zero _ H5))
  have hn7 : variableM + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize P.pow (d * x) variableM = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (variableC * X2)⁻¹ = X3 at *
  generalize eD1 : 1 + -(variableC * X2)⁻¹ ^ 2 = D1 at *
  generalize eD2 : variableM + 1 = D2 at *
  generalize eD3 : 1 + -1 * variableC ^ 2 * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_01Version4_16Rule175XPowerTimesLinearInArccothOfXPowerReduction_holds_real : rubi07_03_01Version4_16Rule175XPowerTimesLinearInArccothOfXPowerReduction.HoldsForAllExponents .real :=
    rubi07_03_01Version4_16Rule175XPowerTimesLinearInArccothOfXPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_01Version4_16Rule175XPowerTimesLinearInArccothOfXPowerReduction_holds_complex : rubi07_03_01Version4_16Rule175XPowerTimesLinearInArccothOfXPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_01Version4_16Rule175XPowerTimesLinearInArccothOfXPowerReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction_holds_complex : rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction, rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.eq (.var "p") (.int 1)) (.int (.var "m"))) (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction_holds_real : rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction, rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.eq (.var "p") (.int 1)) (.int (.var "m"))) (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction_holds_real_integer_exponents : rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction, rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.eq (.var "p") (.int 1)) (.int (.var "m"))) (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_01Version4_16Rule007XPowerTimesPowerOfLinearInArctanhReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction_holds_complex : rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction, rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.eq (.var "p") (.int 1)) (.int (.var "m"))) (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction_holds_real : rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction, rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.eq (.var "p") (.int 1)) (.int (.var "m"))) (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction_holds_real_integer_exponents : rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction, rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.eq (.var "p") (.int 1)) (.int (.var "m"))) (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_01Version4_16Rule008XPowerTimesPowerOfLinearInArccothReductionNondegenerate_holds_real_integer_exponents
