module

public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules001To014OfLinearPower
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9833
  description := "RUBI 6.7.9 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:1" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body → env "a" +
      env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1]
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one] at h ⊢
      exact h
  · filter_upwards with w
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hD0 := hD t hF.self_of_nhds
    have ek : (Real.sinh (env "c" + env "d" * t)) ^ k =
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) * (Real.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.sinh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sinh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    generalize Real.sinh (env "c" + env "d" * t) = z at hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body →
      env "a" + env "b" * Complex.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, hm0, hk0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, en1, hm0, hk1]
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, en1, hm0, hk1, Toolkit.intValue_complex_neg_one] at h ⊢
      exact h
  · filter_upwards with w
    simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, en1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hD0 := hD t hF.self_of_nhds
    have ek : (Complex.sinh (env "c" + env "d" * t)) ^ k =
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) *
        (Complex.sinh (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.sinh (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.sinh (env "c" + env "d" * t)) ^ (k - 1) = Q1
    generalize Complex.sinh (env "c" + env "d" * t) = z at hD0 ⊢
    generalize hE : env "a" + env "b" * z = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopy_holds_complex_integer_exponents : rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate) rfl []
    (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopy, rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate]) (by simp)
    rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopy_holds_real_integer_exponents : rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate) rfl []
    (by simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopy, rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate]) (by simp)
    rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents
