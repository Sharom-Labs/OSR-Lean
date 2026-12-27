module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules001To051
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction with NeQ[Multiply[b, n, Add[p, 1]], 0]; NeQ[r, 0] -/
def rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.var "r")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "r", "m", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int 0), .ne (.app2 .mul (.var "d") (.var "e")) (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 9293
  description := "rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction with NeQ[Multiply[b, n, Add[p, 1]], 0]; NeQ[r, 0]"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:33" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#33"

theorem rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate_holds_real_integer_exponents : rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.conditions rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.body rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.result rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hi2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hr0 : env "r" ≠ 0 := by have h := hc (.ne (.var "r") (.int 0)) (by simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_r : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_r, -Real.log_eq_zero] at h
  have h_r : env "r" = (kr : ℝ) := (intValue?_eq_some_iff _ _).1 hk_r
  rcases hk_m : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_r, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_r, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_r, hk_m, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have g_p := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate])
  have hkp : 0 < kp := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_p; simp only [h_p] at g_p; exact ord _ _ (by simpa using g_p)
  have ep1 : intValue? (env "p" + 1) = some (kp + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ej1 : intValue? (env "m" + -1 * 1) = some (j - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have ej1' : intValue? (env "m" + -1) = some (j - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hp0 : ¬ kp < 0 := by omega
  have hp1 : ¬ kp + 1 < 0 := by omega
  have hkr0 : kr ≠ 0 := by intro h; apply hr0; rw [h_r, h]; simp
  have hEne : ∀ w : ℝ, 0 < env "d" * (env "e" + env "f" * w ^ j) ^ kr → (env "e" + env "f" * w ^ j) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow kr hkr0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.body →
      0 < env "d" * (env "e" + env "f" * w ^ j) ^ kr ∧ 0 < env "c" * w ^ i ∧ w ≠ 0 ∧ (j < 0 → w ≠ 0) := by
    intro w h
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero, hp0] at h
    tauto
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero, hp1, h2, h3, hEne w h1]
    first | done | exact ⟨fun _ => h3, fun _ => h3⟩ | exact fun _ => h3 | exact fun _ => hEne w h1 | exact ⟨fun _ => h3, fun _ => hEne w h1⟩ | exact ⟨h4, fun _ => hEne w h1⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero, hp1, h1, h2, h3, hA0]
    first | done | exact ⟨h4, fun _ => h3⟩ | exact h4 | exact fun _ => hEne w h1 | exact ⟨fun _ => hEne w h1, h4⟩ | exact ⟨h4, fun _ => hEne w h1⟩ | exact ⟨⟨h4, fun _ => hEne w h1⟩, fun _ => h3⟩
  · simp only [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hp1', hp2', ht0, -⟩ := hBody t hF.self_of_nhds
    have hE0 := hEne t hp1'
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (j - 1) * (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp + 1) * (env "e" + env "f" * t ^ j)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.body = Real.log (env "d" * (env "e" + env "f" * t ^ j) ^ kr) * (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp * t⁻¹ := by
      simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.result) =
        fun w => Real.log (env "d" * (env "e" + env "f" * w ^ j) ^ kr) * (env "a" + env "b" * Real.log (env "c" * w ^ i)) ^ (kp + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ + -1 * env "f" * env "m" * env "r" * (env "b" * env "n" * (env "p" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hk_p, hk_r, ep1, ej1, ej1', hm1, hi2, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hEd : HasDerivAt (fun w => (env "e" + env "f" * w ^ j)) (env "f" * ((j : ℝ) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inl ht0)).const_mul _).const_add _
    have hL1 := (Toolkit.hasDerivAt_log_monomial (env "d") (env "e" + env "f" * t ^ j) kr hp1').comp t hEd
    have hL2 := ((Toolkit.hasDerivAt_log_monomial (env "c") t i hp2').const_mul (env "b")).const_add (env "a")
    have hL2p := HasDerivAt.comp t (hasDerivAt_zpow (kp + 1) _ (Or.inr (by omega))) hL2
    refine (((hL1.mul hL2p).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [zpow_sub_one₀ ht0]
    all_goals first
      | (rw [show (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp + 1) = (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp * (env "a" + env "b" * Real.log (env "c" * t ^ i)) by rw [Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega))]]
         generalize (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp = Lk
         generalize (env "a" + env "b" * Real.log (env "c" * t ^ i)) = L2
         generalize Real.log (env "d" * (env "e" + env "f" * t ^ j) ^ kr) = L1
         simp only [div_eq_mul_inv]
         generalize hEe : (env "e" + env "f" * t ^ j) = E at hE0 ⊢
         simp only [h_m, h_n, h_p, h_r] at *
         try casesm* _ ∧ _
         field_simp
         push_cast
         ring)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.5 #30: rewriting as the same integral. -/
theorem rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.conditions
      rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.body rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.result
      rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_real : rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_complex : rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_01_05Rule044LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.5 #33: raising `p` by 1. -/
theorem rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.conditions
      rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.body rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.result
      rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, hbe⟩, hbf⟩, hbg⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbf.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬e + f * P.pow x (m) = 0 ∨ P.powDefined (e + f * P.pow x m) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg] with x hba hbb hbc hbd hbe hbf hbg
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbf0 := K.ne_zero _ _ hbf
    have hbg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => d * P.pow (e + f * P.pow v m) r) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => e + f * P.pow v m) hbb.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.ln (c * P.pow v n)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbf0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbg hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize I.ln (d * P.pow (e + f * P.pow t m) r) = ln1 at *
  generalize P.pow (e + f * P.pow t m) r = W3 at *
  generalize I.ln (c * P.pow t n) = ln2 at *
  generalize P.pow t (m + (-1)) = W4 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz2 : e + f * W5 = z2 at *
  generalize hz6 : a + b * ln2 = z6 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz6
  grind

theorem rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate_holds_real : rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

end

end OSR.Rubi
