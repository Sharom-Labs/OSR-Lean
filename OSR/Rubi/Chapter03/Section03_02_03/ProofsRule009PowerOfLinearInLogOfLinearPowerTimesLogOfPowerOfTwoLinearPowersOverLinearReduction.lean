module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_03.Lemmas.Provenance
import Mathlib.Tactic.Linter.Style
import OSR.Calculus -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Decide
import OSR.Rubi.Chapter03.Section03_02_03.Lemmas.LogarithmOfNestedPowers
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives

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

/-- rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy with NeQ[Multiply[k, n, t, Add[m, 1]], 0]; NeQ[p, 0]; NeQ[q, 0]; NeQ[r, 0] -/
def rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n")))))) (.var "m")) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.app2 .add (.var "j") (.app2 .mul (.var "k") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n")))))) (.app2 .add (.var "m") (.int 1))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.var "r")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "q")) (.var "r")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))), ("I2", .app2 .mul (.pow (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "s", "t", "m", "n", "p", "q", "r"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "h") (.var "j")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "k"))) (.int 0), .int (.var "m"), .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 9251
  description := "rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopy with NeQ[Multiply[k, n, t, Add[m, 1]], 0]; NeQ[p, 0]; NeQ[q, 0]; NeQ[r, 0]"
  provenance := Section03_02_03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:8" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#8"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.conditions rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.body rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.result rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.integrals
  intro env hc x0 hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "h") (.var "j")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "k"))) (.int 0)) (by simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at heq
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hp0 : env "p" ≠ 0 := by have h := hc (.ne (.var "p") (.int 0)) (by simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hq0 : env "q" ≠ 0 := by have h := hc (.ne (.var "q") (.int 0)) (by simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hr0 : env "r" ≠ 0 := by have h := hc (.ne (.var "r") (.int 0)) (by simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hk0 : env "k" ≠ 0 := by intro h; simp [h] at hA0
  have hn0 : env "n" ≠ 0 := by intro h; simp [h] at hA0
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, hk_p, hk_q, -Real.log_eq_zero] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_r : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, hk_p, hk_q, hk_r, -Real.log_eq_zero] at h
  have h_r : env "r" = (kr : ℝ) := (intValue?_eq_some_iff _ _).1 hk_r
  have g_m := hc (.gt (.var "m") (.int 0)) (by simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate])
  have hkm : 0 < km := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_m; simp only [h_m] at g_m
    exact ord _ _ (by simpa using g_m)
  have hkn0 : kn ≠ 0 := by intro h; apply hn0; rw [h_n, h]; simp
  have hkp0 : kp ≠ 0 := by intro h; apply hp0; rw [h_p, h]; simp
  have hkq0 : kq ≠ 0 := by intro h; apply hq0; rw [h_q, h]; simp
  have hkr0 : kr ≠ 0 := by intro h; apply hr0; rw [h_r, h]; simp
  have em1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hm0 : ¬ km < 0 := by omega
  have hm1' : ¬ km + 1 < 0 := by omega
  have hGne : ∀ w : ℝ, 0 < env "i" * (env "g" + env "h" * w) ^ kn → (env "g" + env "h" * w) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow kn hkn0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.body →
      0 < env "i" * (env "g" + env "h" * w) ^ kn ∧ 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) ∧ (env "j" + env "k" * w) ≠ 0 := by
    intro w h
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero, hm0] at h
    first | exact ⟨h.1.1.2, h.1.2.2, h.2⟩ | exact ⟨h.1.1.1.2, h.1.2.2, h.2⟩ | tauto
  have hfac : ∀ w, 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) → (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ env "f" ≠ 0 := by
    intro w h
    obtain ⟨h1, h2, -⟩ := Section03_02_03.hasDerivAt_log_nested_linear_powers (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr w hkp0 hkq0 hkr0 h
    refine ⟨h1, h2, ?_⟩
    rintro h0
    rw [h0, zero_mul, zero_mul, zero_zpow kr hkr0, mul_zero] at h
    exact lt_irrefl 0 h
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2, h3⟩ := hBody w hw
      obtain ⟨hA, hC, hf⟩ := hfac w h2
      simp [Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero, hm1', h1, hA, hC, hGne w h1]
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    obtain ⟨hA, hC, hf⟩ := hfac w h2
    simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero, hm1', h1, h2, hA, hC, hf, hA0, zpow_ne_zero kp hA, zpow_ne_zero kq hC, hGne w h1]
  · simp only [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hpos1, hpos2, hJ0⟩ := hBody x0 hF.self_of_nhds
    have hG0 := hGne x0 hpos1
    obtain ⟨hA0', hC0', hL2⟩ := Section03_02_03.hasDerivAt_log_nested_linear_powers (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr x0 hkp0 hkq0 hkr0 hpos2
    have hh0 : env "h" ≠ 0 := by
      intro h0
      rw [h0, zero_mul, add_zero] at hG0
      apply hG0
      have : env "g" * env "k" = 0 := by rw [h0] at heq; linear_combination -heq
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hk0
    have hJe : (env "j" + env "k" * x0) = env "k" * (env "g" + env "h" * x0) * (env "h")⁻¹ := by
      field_simp
      first | linear_combination heq | linear_combination -heq | linear_combination (-1) * heq
    have hJinv : (env "j" + env "k" * x0)⁻¹ = env "h" * (env "k" * (env "g" + env "h" * x0))⁻¹ := by
      rw [hJe, mul_inv, inv_inv]; ring
    have hΦ1' : HasDerivAt (Φ "I1") ((env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) ^ (km + 1) * (env "a" + env "b" * x0)⁻¹) x0 := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) ^ (km + 1) * (env "c" + env "d" * x0)⁻¹) x0 := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" x0) rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.body = (env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) ^ km * Real.log (env "e" * (env "f" * (env "a" + env "b" * x0) ^ kp * (env "c" + env "d" * x0) ^ kq) ^ kr) * (env "j" + env "k" * x0)⁻¹ := by
      simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.result) =
        fun w => (env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * w) ^ kn)) ^ (km + 1) * Real.log (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) * (env "k" * env "n" * env "t" * (env "m" + 1))⁻¹ +
          -1 * env "b" * env "p" * env "r" * (env "k" * env "n" * env "t" * (env "m" + 1))⁻¹ * Φ "I1" w +
          -1 * env "d" * env "q" * env "r" * (env "k" * env "n" * env "t" * (env "m" + 1))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF, hJinv]
    have hGd : HasDerivAt (fun w => (env "g" + env "h" * w)) (env "h") x0 := by
      simpa using ((hasDerivAt_id' x0).const_mul (env "h")).const_add (env "g")
    have hL1 := (Toolkit.hasDerivAt_log_monomial (env "i") (env "g" + env "h" * x0) kn hpos1).comp x0 hGd
    have hM := (hL1.const_mul (env "t")).const_add (env "s")
    have hMp := HasDerivAt.comp x0 (hasDerivAt_zpow (km + 1) _ (Or.inr (by omega))) hM
    refine ((((hMp.mul hL2).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), div_eq_mul_inv]
    generalize (env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) ^ km = Mk
    generalize (env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) = Mv
    generalize Real.log (env "e" * (env "f" * (env "a" + env "b" * x0) ^ kp * (env "c" + env "d" * x0) ^ kq) ^ kr) = L
    generalize hAe : env "a" + env "b" * x0 = A at hA0' ⊢
    generalize hCe : env "c" + env "d" * x0 = C at hC0' ⊢
    generalize hGe : (env "g" + env "h" * x0) = Gv at hG0 ⊢
    simp only [h_m, h_n, h_p, h_q, h_r] at *
    casesm* _ ∧ _
    field_simp
    push_cast
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.2.3 #8: splitting into two integrals. -/
theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.conditions
      rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.body rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.result
      rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r, env "s" = s, env "t" = t_ at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨⟨hbd, hbe⟩, hbf⟩, hbg⟩, hbh⟩ := hF
  obtain ⟨hn1, he1, hi1, ho1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, hn6, hn7, hn8⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbh.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (s + t_ * I.ln (i * P.pow (g + h * x) n)) (m + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg, hbh] with x hba hbb hbc hbd hbe hbf hbg hbh
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero _ _ hbf
    have hbh0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbh
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg, hbh] with x hba hbb hbc hbd hbe hbf hbg hbh
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero _ _ hbf
    have hbh0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbh
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => s + t_ * I.ln (i * P.pow (g + h * v) n))
    hd1.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => i * P.pow (g + h * v) n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => g + h * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _)).fun_mul (hasDerivAt_fun_comp (f := fun v => e * P.pow (f * P.pow (a + b * v) p * P.pow (c + d * v) q) r)
    (lc.ln _ hbg.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => f * P.pow (a + b * v) p * P.pow
    (c + d * v) q) hbf.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => a + b * v)
    hbd.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hbe.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)))).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) (m + 1) = P.pow
    (s + t_ * I.ln (i * P.pow (g + h * t) n)) m * (s + t_ * I.ln (i * P.pow (g + h * t) n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbg hbh hd1 h1 h2 hp1
  generalize I.ln (e * P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r) = ln1 at *
  generalize P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r = W1 at *
  generalize P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) (m + 1) = W2 at *
  generalize P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) m = W3 at *
  generalize I.ln (i * P.pow (g + h * t) n) = ln2 at *
  generalize P.pow (g + h * t) n = W4 at *
  generalize P.pow (a + b * t) p = W5 at *
  generalize P.pow (c + d * t) q = W6 at *
  generalize hz1 : g + h * t = z1 at *
  generalize hz3 : s + t_ * ln2 = z3 at *
  generalize hz4 : a + b * t = z4 at *
  generalize hz5 : c + d * t = z5 at *
  have hbf_f : f ≠ 0 := by
    rintro rfl
    simp at hbf0
  have hbf_W5 : W5 ≠ 0 := by
    rintro rfl
    simp at hbf0
  have hbf_W6 : W6 ≠ 0 := by
    rintro rfl
    simp at hbf0
  generalize hz8 : j + k * t = z8 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3 hz4 hz5 hz8
  grind

theorem rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate_holds_real : rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_02_03Rule009PowerOfLinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

end

end OSR.Rubi
