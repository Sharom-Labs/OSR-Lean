module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules001To018OfLinearPowerByExpansion
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 10611
  description := "RUBI 4.7.9 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:15" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#15"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.conditions rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.body
    rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.result rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, hsw] at hDw ⊢
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hm0, hk1, Toolkit.intValue_real_neg_one, hsw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cot (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        Real.cos (env "c" + env "d" * t) * (Real.cot (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cot (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt⟩ := hD t hF.self_of_nhds
    have ek : (Real.cot (env "c" + env "d" * t)) ^ k =
        (Real.cot (env "c" + env "d" * t)) ^ (k - 1) * (Real.cot (env "c" + env "d" * t)) := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.cot (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cot (env "c" + env "d" * t)) ^ (k - 1) = Q1
    simp only [Real.cot_eq_cos_div_sin]
    generalize hE : env "a" + env "b" * Real.sin (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.conditions rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.body
    rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.result rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate])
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
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.body →
      Complex.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Complex.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, hm0, hk0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, hkk, hm0, hk0, hsw] at hDw ⊢
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, en1, hm0, hk1, Toolkit.intValue_complex_neg_one, hsw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.cot (env "c" + env "d" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, hkk]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        Complex.cos (env "c" + env "d" * t) * (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Complex.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, en1, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.cot (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Complex.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt⟩ := hD t hF.self_of_nhds
    have ek : (Complex.cot (env "c" + env "d" * t)) ^ k =
        (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) * (Complex.cot (env "c" + env "d" * t)) :=
        by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.cot (env "c" + env "d" * t)) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.cot (env "c" + env "d" * t)) ^ (k - 1) = Q1
    simp only [Complex.cot_eq_cos_div_sin]
    generalize hE : env "a" + env "b" * Complex.sin (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

end

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion_holds_complex_integer_exponents : rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion, rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansion, rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_07_09Rule015LinearPowerTimesCotPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents
