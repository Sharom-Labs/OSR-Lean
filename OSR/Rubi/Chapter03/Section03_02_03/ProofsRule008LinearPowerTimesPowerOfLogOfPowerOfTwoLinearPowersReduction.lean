module

public import OSR.Calculus
public import OSR.Rubi.Chapter03.Section03_02.Lemmas
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.Rubi.Chapter03.Section03_02_03.Lemmas.LogarithmOfNestedPowers
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (g + h x)^m log(e (f (a + b x)^p (c + d x)^q)^r)^s, when h (m + 1) ≠ 0 and p, q, r ≠ 0 -/
def rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.var "r")) (.var "s")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "q")) (.var "r")) (.var "s")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))), ("I2", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "p", "q", "r", "s"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .int (.var "s"), .gt (.var "s") (.int 0), .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 9164
  description := "∫ (g + h x)^m log(e (f (a + b x)^p (c + d x)^q)^r)^s, when h (m + 1) ≠ 0 and p, q, r ≠ 0"
  provenance := Section03_02.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:7" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#7"

theorem rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents : rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.conditions rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.body rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.result rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.integrals
  intro env hc t hF
  have hN_p : env "p" ≠ 0 := by
    have h := hc (.ne (.var "p") (.int 0)) (by simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hN_q : env "q" ≠ 0 := by
    have h := hc (.ne (.var "q") (.int 0)) (by simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hN_r : env "r" ≠ 0 := by
    have h := hc (.ne (.var "r") (.int 0)) (by simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hN_W := hc (.ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hN_W
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_r : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r] at h
  have h_r : env "r" = (kr : ℝ) := (intValue?_eq_some_iff _ _).1 hk_r
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_s : intValue? (env "s") with _ | ks
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s] at h
  have h_s : env "s" = (ks : ℝ) := (intValue?_eq_some_iff _ _).1 hk_s
  have hkp0 : kp ≠ 0 := by intro h; apply hN_p; rw [h_p, h]; simp
  have hkq0 : kq ≠ 0 := by intro h; apply hN_q; rw [h_q, h]; simp
  have hkr0 : kr ≠ 0 := by intro h; apply hN_r; rw [h_r, h]; simp
  have hpos : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.body → 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) := by
    intro w h
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, -Real.log_eq_zero] at h
    first | exact h.1.2 | exact h.2 | exact h.2.2 | exact h.2.1.2 | exact h.2.1
  have hfac : ∀ w, 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) → (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ env "f" ≠ 0 := by
    intro w h
    obtain ⟨h1, h2, -⟩ := Section03_02_03.hasDerivAt_log_nested_linear_powers (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr w hkp0 hkq0 hkr0 h
    refine ⟨h1, h2, ?_⟩
    rintro h0
    rw [h0, zero_mul, zero_mul, zero_zpow kr hkr0, mul_zero] at h
    exact lt_irrefl 0 h
  have hg_s := hc (.gt (.var "s") (.int 0)) (by simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate])
  have hkspos : 0 < ks := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_s
    rw [h_s] at hg_s
    have h' : FieldInterpretation.real.lt ((((0 : ℤ)) : ℚ) : ℝ) ((ks : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_s
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have e1 : intValue? (env "s" + -1 * 1) = some (ks - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_s]; push_cast; ring)
  have e1' : intValue? (env "s" + -1) = some (ks - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_s]; push_cast; ring)
  have hks0 : ¬ ks < 0 := by omega
  have hks1 : ¬ ks - 1 < 0 := by omega
  have e2 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hGb : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.body → (km < 0 → (env "g" + env "h" * w) ≠ 0) := by
    intro w h
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, -Real.log_eq_zero] at h
    first | exact h.1 | exact h.1.1 | tauto
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hpw := hpos w hw
      obtain ⟨hA, hC, hf⟩ := hfac w hpw
      have hg := hGb w hw
      have hg' : km + 1 < 0 → (env "g" + env "h" * w) ≠ 0 := fun h => hg (by omega)
      simp [Defined, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, e1, e1', hks0, hks1, hA, hC, hf, hpw, zpow_ne_zero kp hA, zpow_ne_zero kq hC, -Real.log_eq_zero]
      first | done | exact hg' | tauto
  · filter_upwards [hF] with w hw
    have hpw := hpos w hw
    obtain ⟨hA, hC, hf⟩ := hfac w hpw
    have hg := hGb w hw
    have hg' : km + 1 < 0 → (env "g" + env "h" * w) ≠ 0 := fun h => hg (by omega)
    simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, e1, e1', hks0, hks1, hA, hC, hf, hpw, hN_W, zpow_ne_zero kp hA, zpow_ne_zero kq hC, -Real.log_eq_zero]
    first | done | exact hg' | tauto
  · simp only [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hpt := hpos t hF.self_of_nhds
    have hG0' := hGb t hF.self_of_nhds
    have hG0 : (env "g" + env "h" * t) ≠ 0 ∨ 0 ≤ km := by
      by_cases h : km < 0
      · exact Or.inl (hG0' h)
      · exact Or.inr (by omega)
    have hG1 : (env "g" + env "h" * t) ≠ 0 ∨ 0 ≤ km + 1 := by
      rcases hG0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    obtain ⟨hA, hC, hL⟩ := Section03_02_03.hasDerivAt_log_nested_linear_powers (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr t hkp0 hkq0 hkr0 hpt
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" + env "h" * t) ^ (km + 1) * (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) * (env "a" + env "b" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, e1, e1', hks0, hks1, -Real.log_eq_zero]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" + env "h" * t) ^ (km + 1) * (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, e1, e1', hks0, hks1, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.body = (env "g" + env "h" * t) ^ km * (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ ks := by
      simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, eval, FieldInterpretation.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate.result) =
        fun w => (((((env "g" + (env "h" * w)) ^ (km + 1) * Real.log (env "e" * ((env "f" * (env "a" + (env "b" * w)) ^ kp) * (env "c" + (env "d" * w)) ^ kq) ^ kr) ^ ks) * (env "h" * (env "m" + 1))⁻¹) + (((((((-1) * env "b") * env "p") * env "r") * env "s") * (env "h" * (env "m" + 1))⁻¹) * Φ "I1" w)) + (((((((-1) * env "d") * env "q") * env "r") * env "s") * (env "h" * (env "m" + 1))⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -Real.log_eq_zero]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hGd : HasDerivAt (fun w => (env "g" + env "h" * w)) (env "h") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "h")).const_add (env "g")
    have hGp := HasDerivAt.comp t (hasDerivAt_zpow (km + 1) _ hG1) hGd
    have hLs := HasDerivAt.comp t (hasDerivAt_zpow ks _ (Or.inr (by omega))) hL
    refine ((((hGp.mul hLs).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hk' : (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ ks = (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) * (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) := by
      rw [← Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hk']
    rw [Toolkit.real_zpow_succ_of _ _ hG0]
    simp only [h_p, h_q, h_r, h_m, h_s] at *
    try casesm* _ ∧ _
    generalize (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) = Lk
    generalize Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr) = Lm
    generalize (env "g" + env "h" * t) ^ km = Gk
    generalize hAe : env "a" + env "b" * t = A at hA ⊢
    generalize hCe : env "c" + env "d" * t = C at hC ⊢
    field_simp
    subst hAe hCe
    push_cast
    ring

end

end OSR.Rubi
