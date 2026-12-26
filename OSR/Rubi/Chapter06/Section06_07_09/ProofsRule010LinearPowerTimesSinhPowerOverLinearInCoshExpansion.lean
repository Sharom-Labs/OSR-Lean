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

/-- integration.rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))),
    ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 9834
  description := "RUBI 6.7.9 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:10" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#10"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.conditions rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.body
    rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.result rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hkpos : 1 < k := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate])
    have h' : (1 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk2 : ¬ k - 2 < 0 := by omega
  have en2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.body → env "a" +
      env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, hm0, hk0, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en2, hm0, hk2, Toolkit.intValue_real_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 2)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en2]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 2) * Real.cosh (env "c" + env "d" * t)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en2]
    have hΦ3' : HasDerivAt (Φ "I3")
        ((env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ (k - 2) *
            (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.real, hkm, en2, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.result) = fun w => -(env "a" / env "b" ^ 2) * Φ "I1" w +
            Φ "I2" w / env "b" + (env "a" ^ 2 - env "b" ^ 2) / env "b" ^ 2 * Φ "I3" w := by
      funext w
      simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.sinh (env "c" + env "d" * t)) ^ k *
            (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.div_const _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    have hDt := hD t hF.self_of_nhds
    have eX : (Real.sinh (env "c" + env "d" * t)) ^ k =
        (Real.sinh (env "c" + env "d" * t)) ^ (k - 2) * (Real.sinh (env "c" + env "d" * t)) ^ 2 :=
        by
      have := Toolkit.zpow_add_natCast_of_nonneg (Real.sinh (env "c" + env "d" * t)) (k - 2) 2 (by omega)
      rwa [show k - 2 + ((2 : ℕ) : ℤ) = k by push_cast; ring] at this
    rw [eX, Real.sinh_sq]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.sinh (env "c" + env "d" * t)) ^ (k - 2) = QA
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.conditions rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.body
    rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.result rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have hkpos : 1 < k := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    have h'' : (1 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hm0 : ¬ m < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk2 : ¬ k - 2 < 0 := by omega
  have en2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.body →
      env "a" + env "b" * Complex.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, hm0, hk0, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have hDw := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkm, en2, hm0, hk2, Toolkit.intValue_complex_neg_one] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb]
  · simp only [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm, en2]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2) *
        Complex.cosh (env "c" + env "d" * t)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, en2]
    have hΦ3' : HasDerivAt (Φ "I3")
        ((env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2) *
            (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.complex, hkm, en2, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.result) = fun w => -(env "a" / env "b" ^ 2) * Φ "I1" w +
            Φ "I2" w / env "b" + (env "a" ^ 2 - env "b" ^ 2) / env "b" ^ 2 * Φ "I3" w := by
      funext w
      simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
      ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Complex.sinh (env "c" + env "d" * t)) ^ k *
            (env "a" + env "b" * Complex.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.div_const _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    have hDt := hD t hF.self_of_nhds
    have eX : (Complex.sinh (env "c" + env "d" * t)) ^ k =
        (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2) *
        (Complex.sinh (env "c" + env "d" * t)) ^ 2 := by
      have := Toolkit.zpow_add_natCast_of_nonneg (Complex.sinh (env "c" + env "d" * t)) (k - 2) 2 (by omega)
      rwa [show k - 2 + ((2 : ℕ) : ℤ) = k by push_cast; ring] at this
    rw [eX, Complex.sinh_sq]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Complex.sinh (env "c" + env "d" * t)) ^ (k - 2) = QA
    generalize hE : env "a" + env "b" * Complex.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_complex_integer_exponents : rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion, rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion_holds_real_integer_exponents : rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion, rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate_holds_real_integer_exponents
