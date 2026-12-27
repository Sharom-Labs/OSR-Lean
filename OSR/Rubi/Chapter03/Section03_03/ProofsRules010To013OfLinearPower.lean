module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To013WithPowersOfLinearInLogOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy with NeQ[Multiply[b, e, n, Add[p, 1]], 0]; NeQ[Multiply[b, n, Add[p, 1]], 0] -/
def rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int 1)))), ("I2", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0), .gt (.int (-1)) (.var "p"), .gt (.var "q") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9243
  description := "rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy with NeQ[Multiply[b, e, n, Add[p, 1]], 0]; NeQ[Multiply[b, n, Add[p, 1]], 0]"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:12" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#12"

theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA1
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q, -Real.log_eq_zero] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have g_hkq := hc (.gt (.var "q") (.int 0)) (by simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  have hkq : 0 < kq := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_hkq; simp only [h_q] at g_hkq
    exact ord _ _ (by push_cast; simpa using g_hkq)
  have g_hkp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  have hkp : kp < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_hkp; simp only [h_p] at g_hkp
    exact ord _ _ (by push_cast; simpa using g_hkp)
  have hi0 : i ≠ 0 := by intro h; simp [h_n, h] at hA0
  have eq1 : intValue? (env "q" + -1 * 1) = some (kq - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have eq1' : intValue? (env "q" + -1) = some (kq - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have ep1 : intValue? (env "p" + 1) = some (kp + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hq0 : ¬ kq < 0 := by omega
  have hq1 : ¬ kq - 1 < 0 := by omega
  have hD : ∀ w : ℝ, 0 < env "c" * (env "d" + env "e" * w) ^ i → env "d" + env "e" * w ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow i hi0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body →
      0 < env "c" * (env "d" + env "e" * w) ^ i ∧ (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w) ^ i)) ≠ 0 := by
    intro w h
    simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hk_q, hk_p, hk_n, eq1, eq1', ep1, hm1, h2, -Real.log_eq_zero, hq0] at h
    first | exact ⟨h.1.2, h.2 (by omega)⟩ | exact ⟨h.1.2.2, h.2 (by omega)⟩ | exact ⟨h.1.2, h.2.2 (by omega)⟩
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2'⟩ := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, hk_q, hk_p, hk_n, eq1, eq1', ep1, hm1, h2, -Real.log_eq_zero, hq0, hq1, h1, h2', hD w h1]
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hBody w hw
    simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_q, hk_p, hk_n, eq1, eq1', ep1, hm1, h2, -Real.log_eq_zero, hq0, h1, h2', hD w h1, hA0, hA1]
  · simp only [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hpos, hM0⟩ := hBody t hF.self_of_nhds
    have hD0 := hD t hpos
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" + env "g" * t) ^ (kq - 1) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (kp + 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hk_q, hk_p, hk_n, eq1, eq1', ep1, hm1, h2, -Real.log_eq_zero]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" + env "g" * t) ^ kq * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (kp + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hk_q, hk_p, hk_n, eq1, eq1', ep1, hm1, h2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body = (env "f" + env "g" * t) ^ kq * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ kp := by
      simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hk_q, hk_p, hk_n, eq1, eq1', ep1, hm1, h2, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result) =
        fun w => (env "d" + env "e" * w) * (env "f" + env "g" * w) ^ kq * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w) ^ i)) ^ (kp + 1) * (env "b" * env "e" * env "n" * (env "p" + 1))⁻¹ +
          env "q" * (env "e" * env "f" + -1 * env "d" * env "g") * (env "b" * env "e" * env "n" * (env "p" + 1))⁻¹ * Φ "I1" w +
          -1 * (env "q" + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_q, hk_p, hk_n, eq1, eq1', ep1, hm1, h2, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hFd : HasDerivAt (fun w => (env "f" + env "g" * w)) (env "g") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
    have hFp := HasDerivAt.comp t (hasDerivAt_zpow kq _ (Or.inr (by omega))) hFd
    have hL := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t) i hpos).comp t hDd
    have hΛ := (hL.const_mul (env "b")).const_add (env "a")
    have hΛp := HasDerivAt.comp t (hasDerivAt_zpow (kp + 1) _ (Or.inl hM0)) hΛ
    refine (((((hDd.mul hFp).mul hΛp).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [zpow_add_one₀ hM0, show (env "f" + env "g" * t) ^ kq = (env "f" + env "g" * t) ^ (kq - 1) * (env "f" + env "g" * t) by rw [← Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel],
      div_eq_mul_inv]
    generalize (env "f" + env "g" * t) ^ (kq - 1) = Fk
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ kp = Mp
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) = M
    generalize hDe : (env "d" + env "e" * t) = D at hD0 ⊢
    simp only [h_q, h_p, h_n] at *
    casesm* _ ∧ _
    field_simp
    subst hDe
    push_cast
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.3 #11: rewriting as the same integral. -/
theorem rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated.conditions
      rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated.body rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated.result
      rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated_holds_real : rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated_holds_complex : rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.3 #13: rewriting as the same integral. -/
theorem rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.conditions
      rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.body rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.result
      rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_real : rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_complex : rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.3 #12: splitting into two integrals. -/
theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions
      rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result
      rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hl1, ho1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, ⟨hn6, hn7⟩, hn8⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => f + g * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow (d + e * v) n)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v) n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => d + e * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + 1) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p * (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f + g * t) (q + (-1)) = P.pow (f + g * t) q / (f + g * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * t) (q + (-1)) = W3 at *
  generalize P.pow (f + g * t) q = W4 at *
  generalize P.pow (d + e * t) n = W5 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz4
  grind

theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real : rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.conditions rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.body rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.result rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨H1, Hg1, H2, ⟨k1, hi1⟩, ⟨k2, hi2⟩, -, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : q = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (f + g
      * x) ((k2 : 𝕜) / 2) * (f + g * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow (f + g
      * x) ((k2 : 𝕜) / 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow (a + b * I.ln (c * P.pow (d + e
      * x) n)) ((k1 : 𝕜) / 2) * (a + b * I.ln (c * P.pow (d + e * x) n))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := (k1 : 𝕜) / 2 + -1
      * 1) (r := P.pow (a + b * I.ln (c * P.pow (d + e * x) n)) ((k1 : 𝕜) / 2) * (a + b * I.ln (c
      * P.pow (d + e * x) n))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2]
  have hn1 : (k2 : 𝕜) + 2 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination (1 / 2) * h)
  have hn2 : g * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show g * ((k2 : 𝕜) / 2 + 1) = (1 / 2) * g * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨⟨hp1.1, ⟨H11, H12⟩, hp5.1⟩, (L.pow.ne_zero _ _ H11)⟩, ⟨⟨⟨⟨hp1.1, ⟨H11, H12⟩, H13⟩, hn2⟩,
      hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H12 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H11)
  have hx2 : a + b * I.ln (c * P.pow (d + e * x) n) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn3 : (k2 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k2 : 𝕜) / 2 + 1 = (1 / 2) * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize P.pow (f + g * x) ((k2 : 𝕜) / 2) = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize P.pow (a + b * X3) ((k1 : 𝕜) / 2) = X4 at *
  generalize eD1 : a + b * X3 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : (k2 : 𝕜) / 2 + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.heads rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.heads], fun E _ =>
    rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.heads rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
