module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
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

/-- rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction with NeQ[Multiply[Add[q, 1], Add[Multiply[e, f], Multiply[-1, d, g]]], 0]; NeQ[n, 0] -/
def rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "x") (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "q", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0), .eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0), .int (.var "p"), .gt (.var "p") (.int 0), .gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9242
  description := "rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction with NeQ[Multiply[Add[q, 1], Add[Multiply[e, f], Multiply[-1, d, g]]], 0]; NeQ[n, 0]"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:22" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#22"

theorem rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.conditions rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.result rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hmq := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0)) (by simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hmq
  have hA0 := hc (.ne (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)) (by simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hn0 : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_q, -Real.log_eq_zero] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_q, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_q, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have g_hkp := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
  have hkp : 0 < kp := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_hkp; simp only [h_p] at g_hkp
    exact ord _ _ (by push_cast; simpa using g_hkp)
  have g_hkq := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
  have hkq : kq < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_hkq; simp only [h_q] at g_hkq
    exact ord _ _ (by push_cast; simpa using g_hkq)
  have hk : k = -kq - 2 := by
    have : (k : ℝ) = ((-kq - 2 : ℤ) : ℝ) := by push_cast; rw [← h_m, ← h_q]; linear_combination hmq
    exact_mod_cast this
  have hi0 : i ≠ 0 := by intro h; apply hn0; rw [h_n, h]; simp
  have eq1 : intValue? (env "q" + 1) = some (kq + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have em1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k + 1 < 0 := by omega
  have hkp0 : ¬ kp < 0 := by omega
  have hkp1 : ¬ kp - 1 < 0 := by omega
  have hw0 : ∀ w : ℝ, 0 < env "c" * w ^ i → w ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow i hi0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.body →
      (env "d" + env "e" * w) ≠ 0 ∧ 0 < env "c" * w ^ i := by
    intro w h
    simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero, hk0, hkp0] at h
    first | exact ⟨h.1 (by omega), h.2.2⟩ | exact ⟨h.1.2 (by omega), h.2.2⟩ | exact ⟨h.1.2 (by omega), h.2.2.2⟩
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h3⟩ := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero, hk1, hkp1, h1, hw0 w h3]
    first | exact h3 | done | exact ⟨fun _ => hw0 w h3, h3⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h3⟩ := hBody w hw
    simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero, hk1, hkp0, h1, hA0]
    first | exact h3 | done | exact ⟨fun _ => hw0 w h3, h3⟩
  · simp only [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hD0, hpos⟩ := hBody t hF.self_of_nhds
    have ht0 := hw0 t hpos
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" + env "g" * t) ^ (k + 1) * (env "d" + env "e" * t) ^ (kq + 1) * (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp - 1) * t⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.body = (env "f" + env "g" * t) ^ k * (env "d" + env "e" * t) ^ kq * (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp := by
      simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => (env "f" + env "g" * w) ^ (k + 1) * (env "d" + env "e" * w) ^ (kq + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ i)) ^ kp * ((env "q" + 1) * (env "e" * env "f" + -1 * env "d" * env "g"))⁻¹ +
          -1 * env "b" * env "n" * env "p" * ((env "q" + 1) * (env "e" * env "f" + -1 * env "d" * env "g"))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hFd : HasDerivAt (fun w => (env "f" + env "g" * w)) (env "g") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
    have hFp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))) hFd
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hDp := HasDerivAt.comp t (hasDerivAt_zpow (kq + 1) _ (Or.inl hD0)) hDd
    have hL := Toolkit.hasDerivAt_log_monomial (env "c") t i hpos
    have hΛ := (hL.const_mul (env "b")).const_add (env "a")
    have hΛp := HasDerivAt.comp t (hasDerivAt_zpow kp _ (Or.inr (by omega))) hΛ
    refine ((((hFp.mul hDp).mul hΛp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of (env "f" + env "g" * t) k (Or.inr (by omega)), zpow_add_one₀ hD0 kq,
      show (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp = (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp - 1) * (env "a" + env "b" * Real.log (env "c" * t ^ i)) by rw [← Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel],
      div_eq_mul_inv]
    generalize (env "f" + env "g" * t) ^ k = Fk
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp - 1) = Lp
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ i)) = L
    generalize hDe : (env "d" + env "e" * t) = D at hD0 ⊢
    simp only [h_m, h_q, h_p, h_n] at *
    rw [hk]
    have hK0 := hc (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval] at hK0
    have hK1 : env "e" * env "f" + -1 * env "d" * env "g" ≠ 0 := by intro h; apply hK0; linear_combination h
    have hq1 : (kq : ℝ) + 1 ≠ 0 := by
      intro h; have : kq = -1 := by exact_mod_cast (show ((kq : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) by push_cast; linear_combination h)
      omega
    generalize hKe : env "e" * env "f" + -1 * env "d" * env "g" = K at hK1 ⊢
    casesm* _ ∧ _
    field_simp
    subst hDe hKe
    push_cast
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.4 #20: rewriting as the same integral. -/
theorem rubi03_01_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.conditions
      rubi03_01_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.body rubi03_01_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.result
      rubi03_01_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_01_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_01_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_real : rubi03_01_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_01_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_01_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_complex : rubi03_01_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_01_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.4 #22: raising `m` by 1 and `q` by 1 and lowering `p` by 1. -/
theorem rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.result
      rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨hn1, he1, hi1, ho1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ P.powDefined x (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe] with x hba hbb hbc hbd hbe
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f + g * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow v n)) hbe.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = P.pow (a + b * I.ln (c * P.pow t n))
    p / (a + b * I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (f + g * t) (m + 1) = P.pow (f + g * t) m * (f + g * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (f + g * t) (m + 1) = W3 at *
  generalize P.pow (d + e * t) (q + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f + g * t) m = W5 at *
  generalize P.pow (d + e * t) q = W6 at *
  generalize P.pow t n = W7 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz5 : a + b * ln1 = z5 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz5
  grind

theorem rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

