module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.OffLogLaws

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

/-- rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction with NeQ[Multiply[d, f, Add[q, 1]], 0]; NeQ[Multiply[d, Add[q, 1]], 0] -/
def rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0), .int (.var "p"), .gt (.var "p") (.int 0), .gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 9241
  description := "rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction with NeQ[Multiply[d, f, Add[q, 1]], 0]; NeQ[Multiply[d, Add[q, 1]], 0]"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:10" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#10"

theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.conditions rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.result rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hmq := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0)) (by simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hmq
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hA1 := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA1
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_q, -Real.log_eq_zero] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_q, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_q, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have g_hkp := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
  have hkp : 0 < kp := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_hkp; simp only [h_p] at g_hkp
    exact ord _ _ (by push_cast; simpa using g_hkp)
  have g_hkq := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
  have hkq : kq < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_hkq; simp only [h_q] at g_hkq
    exact ord _ _ (by push_cast; simpa using g_hkq)
  have hk : k = -kq - 2 := by
    have : (k : ℝ) = ((-kq - 2 : ℤ) : ℝ) := by push_cast; rw [← h_m, ← h_q]; linear_combination hmq
    exact_mod_cast this
  have eq1 : intValue? (env "q" + 1) = some (kq + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have em1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k + 1 < 0 := by omega
  have hkp0 : ¬ kp < 0 := by omega
  have hkp1 : ¬ kp - 1 < 0 := by omega
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.body →
      (env "d" + env "e" * w) ≠ 0 ∧ (i < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ i := by
    intro w h
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero, hk0, hkp0] at h
    first | exact ⟨h.1 (by omega), h.2.1, h.2.2⟩ | exact ⟨h.1.1 (by omega), h.2.1, h.2.2⟩ | exact ⟨h.1.2 (by omega), h.2.1, h.2.2⟩
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero, hk0, hkp1, h1]
    first | exact ⟨h2', h3⟩ | done
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hBody w hw
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero, hk1, hkp0, h1, hA0, hA1]
    first | exact ⟨h2', h3⟩ | done
  · simp only [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hD0, -, hpos⟩ := hBody t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + env "e" * t) ^ (kq + 1) * (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp - 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t) ^ kq * (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp := by
      simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero]
    set W1 := (env "d" * env "f" * (env "q" + 1))⁻¹ with hW1_def
    have hW2e : (env "d" * (env "q" + 1))⁻¹ = env "f" * W1 := by
      rw [hW1_def]; casesm* _ ∧ _; field_simp
    have hU : env "d" * env "f" * (env "q" + 1) * W1 = 1 := by
      rw [hW1_def]; exact mul_inv_cancel₀ (by simp only [ne_eq, mul_eq_zero, not_or]; tauto)
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => -1 * (env "f" * w) ^ (k + 1) * (env "d" + env "e" * w) ^ (kq + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ i)) ^ kp * W1 + env "b" * env "n" * env "p" * (env "f" * W1) * Φ "I1" w := by
      funext w
      rw [← hW2e]
      simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero, hW1_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))) ((hasDerivAt_id' t).const_mul (env "f"))
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hDp := HasDerivAt.comp t (hasDerivAt_zpow (kq + 1) _ (Or.inl hD0)) hDd
    have hL := Toolkit.hasDerivAt_log_monomial (env "c") t i hpos
    have hZ := Toolkit.mul_intCast_div_self_of_monomial_pos (env "c") t i hpos
    have hΛ := (hL.const_mul (env "b")).const_add (env "a")
    have hΛp := HasDerivAt.comp t (hasDerivAt_zpow kp _ (Or.inr (by omega))) hΛ
    refine (((((hEp.const_mul (-1)).mul hDp).mul hΛp).mul_const W1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of (env "f" * t) k (Or.inr (by omega)), zpow_add_one₀ hD0 kq,
      show (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp = (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp - 1) * (env "a" + env "b" * Real.log (env "c" * t ^ i)) by rw [← Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "f" * t) ^ k = Ek
    generalize (env "d" + env "e" * t) ^ kq = Dq
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp - 1) = Lp
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ i)) = L
    generalize (i : ℝ) / t = Z at hZ ⊢
    clear_value W1
    simp only [h_m, h_q, h_p, h_n] at hU ⊢
    rw [hk]
    push_cast
    linear_combination (-Dq * Ek * Lp * W1 * env "b" * env "d" * env "f" * (kp : ℝ) - Dq * Ek * Lp * W1 * env "b" * env "e" * env "f" * (kp : ℝ) * t) * hZ + (Dq * Ek * L * Lp) * hU

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.4 #10: raising `q` by 1 and lowering `p` by 1. -/
theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.result
      rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, hl1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v)
    hd1.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow v n)) hbe.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = P.pow (a + b * I.ln (c * P.pow t n))
    p / (a + b * I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (d + e * t) (q + 1) = W3 at *
  generalize P.pow (f * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W5 at *
  generalize P.pow (f * t) m = W6 at *
  generalize P.pow t n = W7 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t = z2 at *
  generalize hz5 : a + b * ln1 = z5 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz5
  grind

theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

/-! Rules whose substitution is `y = x ^ n`. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.conditions rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.body rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.result rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, hi1⟩, Ho1, ⟨k2, rfl⟩, Hg1, Ho2, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = -q + (k1 : 𝕜) - 2 := by linear_combination hi1
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := f * x) (e := -q + (k1 : 𝕜) - 2 + 1) (r := P.pow (f
      * x) (-q + (k1 : 𝕜) - 2) * (f * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := q + 1) (r := P.pow (d + e * x) q * (d + e
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := -q + (k1 : 𝕜) - 2 + 1 + -1) (r := P.pow (f
      * x) (-q + (k1 : 𝕜) - 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := q + 1 + -1) (r := P.pow (d + e * x) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k2 : 𝕜)) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : (a + b * I.ln (c * P.pow x n)) ^ (k2 - 1) = (a + b * I.ln (c * P.pow x n)) ^ k2
      * (a + b * I.ln (c * P.pow x n))⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H11) 1 (-1)
          (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k2 : 𝕜) + -1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k2 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k2 : 𝕜) + -1 * 1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k2 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  simp only [hp6.2, hp7.2, hp8.2]
  have hn1 : q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Hg2
      (by push_cast; linear_combination -h)
  have hn2 : d * f * (q + 1) ≠ 0 := by
    rw [show d * f * (q + 1) = d * f * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : d * (q + 1) ≠ 0 := by
    rw [show d * (q + 1) = d * (q + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨⟨⟨H7, hp2.1⟩, ⟨H9, H10⟩, hp6.1⟩, ⟨H7, hp2.1⟩, ⟨H9, H10⟩, hp8.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩,
      ⟨H9, H10⟩, hp6.1⟩, hn2⟩, hn3⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (f * x) (-q + (k1 : 𝕜) - 2) = X3 at *
  generalize I.ln (c * X2) = X4 at *
  generalize (a + b * I.ln (c * X2)) ^ k2 = X5 at *
  generalize eD1 : a + b * I.ln (c * X2) = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads], fun E _ =>
    rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
