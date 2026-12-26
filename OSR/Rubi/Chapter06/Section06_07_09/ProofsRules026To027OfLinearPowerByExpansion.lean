module

public import OSR.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Semantics
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem Section06_07_09.coth_eq_one_sub_two_div_one_sub_exp (v : ℝ) (hv : Real.sinh v ≠ 0) :
    1 - Real.exp (2*v) ≠ 0 ∧
    RealFunctions.coth v = 1 - 2*(1 - Real.exp (2*v))⁻¹ := by
  have v0 : v ≠ 0 := by intro h; simp [h] at hv
  have denom : 1 - Real.exp (2*v) ≠ 0 := by
    intro h
    have e : Real.exp (2*v) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have := Real.exp_injective e
    exact v0 (by linarith)
  refine ⟨denom, ?_⟩
  rw [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, one_div, inv_div]
  rw [show Real.exp (2*v) = Real.exp v * Real.exp v by rw [two_mul, Real.exp_add]] at denom ⊢
  rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  rw [Real.sinh_eq, Real.exp_neg] at hv
  field_simp [Real.exp_ne_zero, denom] at hv ⊢
  ring_nf at hv ⊢
  all_goals grind

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9910
  description := "RUBI 6.7.9 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:26" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#26"

/-- integration.rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9911
  description := "RUBI 6.7.9 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:27" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#27"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.conditions rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.body
    rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.result rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        RealFunctions.coth] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkk, ep1, hm0, hk0, hq1, Toolkit.intValue_real_neg_one, RealFunctions.coth, huw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (q - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, ep1, RealFunctions.coth]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cosh (env "c" + env "d" * t)) ^ (q - 1) *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk, ep1, Toolkit.intValue_real_neg_one, RealFunctions.coth]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cosh (env "c" + env "d" * t)) ^ q *
        ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule026LinearPowerTimesCoshPowerTimesCothPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.coth]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eA : (Real.cosh (env "c" + env "d" * t)) ^ (q) =
        (Real.cosh (env "c" + env "d" * t)) ^ (q - 1) * (Real.cosh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.cosh (env "c" + env "d" * t)) (q - 1) 1 (by omega)
      rwa [show q - 1 + ((1 : ℕ) : ℤ) = q by push_cast; ring, pow_one] at this
    rw [eA]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cosh (env "c" + env "d" * t)) ^ (q - 1) = QA
    generalize ((Real.tanh (env "c" + env "d" * t))⁻¹) ^ (k) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body → env "a" +
      env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        RealFunctions.sech] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, ep1', hm0, hk1, hq1', Toolkit.intValue_real_neg_one, RealFunctions.sech] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q + 1) *
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, ep1', RealFunctions.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q + 1) *
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, ep1', Toolkit.intValue_real_neg_one, RealFunctions.sech]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q *
        (Real.tanh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule027LinearPowerTimesSechPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.sech]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hDt := hD t hF.self_of_nhds
    have eA : ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q + 1) =
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q) * ((Real.cosh (env "c" + env "d" * t))⁻¹) :=
        by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.cosh (env "c" + env "d" * t))⁻¹) (q) 1 (by omega)
      rwa [show q + ((1 : ℕ) : ℤ) = q + 1 by push_cast; ring, pow_one] at this
    have eB : (Real.tanh (env "c" + env "d" * t)) ^ (k) =
        (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) * (Real.tanh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.tanh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eA, eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q) = QA
    generalize (Real.tanh (env "c" + env "d" * t)) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [Real.tanh_eq_sinh_div_cosh]
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

end

end OSR.Rubi
