module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Rubi.Chapter03.Section03_03.StatedRules042To057OfTwoFactorsOfLinearInLogOfLinear
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives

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

/-- rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction with NeQ[Multiply[2, m], 0]; NeQ[n, 0] -/
def rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.int 2) (.var "m")) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9292
  description := "rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction with NeQ[Multiply[2, m], 0]; NeQ[n, 0]"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:31" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#31"

theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate_holds_real_integer_exponents : rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.body rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.result rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hi2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hA0 := hc (.ne (.app2 .mul (.int 2) (.var "m")) (.int 0)) (by simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hn0 : env "n" ≠ 0 := by have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_m : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have g_p := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate])
  have hkp : 0 < kp := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_p; simp only [h_p] at g_p; exact ord _ _ (by simpa using g_p)
  have ep1 : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hp0 : ¬ kp < 0 := by omega
  have hp1 : ¬ kp - 1 < 0 := by omega
  have hi0 : i ≠ 0 := by intro h; apply hn0; rw [h_n, h]; simp
  have hj0 : j ≠ 0 := by intro h; apply hA0; rw [h_m, h]; simp
  have hDne : ∀ w : ℝ, 0 < env "c" * (env "d" + env "e" * w) ^ i → (env "d" + env "e" * w) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow i hi0, mul_zero] at h; exact lt_irrefl 0 h
  have hwne : ∀ w : ℝ, 0 < env "f" * w ^ j → w ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow j hj0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.body →
      0 < env "f" * w ^ j ∧ 0 < env "c" * (env "d" + env "e" * w) ^ i := by
    intro w h
    simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, ep1, ep1', hm1, hi2, -Real.log_eq_zero, hp0, hp1] at h
    first | exact ⟨h.1.1.2, h.1.2.2⟩ | exact ⟨h.1.1.2, h.1.2.2.2⟩ | exact ⟨h.1.1.2, h.1.2⟩ | tauto
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, ep1, ep1', hm1, hi2, -Real.log_eq_zero, hp0, hp1, h1, h2, hDne w h2, hwne w h1]
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hk_p, ep1, ep1', hm1, hi2, -Real.log_eq_zero, hp0, hp1, h1, h2, hDne w h2, hwne w h1, hA0]
  · simp only [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hp1', hp2'⟩ := hBody t hF.self_of_nhds
    have ht0 := hwne t hp1'
    have hD0 := hDne t hp2'
    have hΦ' : HasDerivAt (Φ "I1") (Real.log (env "f" * t ^ j) ^ 2 * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (kp - 1) * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_n, hk_p, ep1, ep1', hm1, hi2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.body = Real.log (env "f" * t ^ j) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ kp * t⁻¹ := by
      simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, ep1, ep1', hm1, hi2, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.result) =
        fun w => Real.log (env "f" * w ^ j) ^ 2 * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w) ^ i)) ^ kp * (2 * env "m")⁻¹ + -1 * env "b" * env "e" * env "n" * env "p" * (2 * env "m")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hk_p, ep1, ep1', hm1, hi2, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hL1 := Toolkit.hasDerivAt_log_monomial (env "f") t j hp1'
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hL2 := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t) i hp2').comp t hDd
    have hΛ := (hL2.const_mul (env "b")).const_add (env "a")
    have hΛp := HasDerivAt.comp t (hasDerivAt_zpow kp _ (Or.inr (by omega))) hΛ
    refine ((((hL1.pow 2).mul hΛp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    rw [show (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ kp = (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (kp - 1) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) by rw [← Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (kp - 1) = Lk
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) = Lm
    generalize Real.log (env "f" * t ^ j) = L1
    simp only [div_eq_mul_inv]
    generalize hDe : (env "d" + env "e" * t) = D at hD0 ⊢
    simp only [h_m, h_n, h_p] at *
    try casesm* _ ∧ _
    field_simp
    push_cast
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.3 #32: rewriting as the same integral. -/
theorem rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.conditions
      rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.body rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.result
      rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_real : rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_complex : rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_03Rule042XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.3 #31: lowering `p` by 1. -/
theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions
      rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.body rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.result
      rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => f * P.pow v m) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).fun_pow 2).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln
    (c * P.pow (d + e * v) n)) hbe.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v) n)
    (lc.ln _ hbd.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => d + e * v) hbc.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p / (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize I.ln (f * P.pow t m) = ln2 at *
  generalize P.pow (d + e * t) n = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp
  subst hz3 hz5
  grind

theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate_holds_real : rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution` with the condition `e g - d h = 0` for the list's `e f - d g = 0`. -/
def rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected : CalculusRule := { rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution with
  id := rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.id ++ "Corrected"
  conditions := .eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul
    (.int (-1)) (.var "d")) (.var "h"))) (.int 0) :: rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.conditions.tail }

/-- RUBI 3.3 #33: `g + h x = g (d + e x)/d` if `e g = d h`. -/
theorem rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected.conditions rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected.body
      rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected.result rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected.integrals rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected.substs := by
  intro env hcs t hF
  simp [rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected, rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hg, -, -, -, -, -, hd, he, -⟩ := hcs
  have key : ∀ v, g + h * v = g * (d + e * v) * d⁻¹ := fun v => by
    field_simp
    linear_combination -v * hg
  have hu : HasDerivAt (fun v => d + e * v) e t := by
    simpa using ((hasDerivAt_id t).const_mul e).const_add d
  have tr : ∀ {Q : 𝕜 → Prop}, (∀ᶠ v in 𝓝 t, Q (d + e * v)) → ∀ᶠ u in 𝓝 (d + e * t), Q u := by
    intro Q h
    have hc : Tendsto (fun u => (u - d) * e⁻¹) (𝓝 (d + e * t)) (𝓝 t) := by
      have : ContinuousAt (fun u => (u - d) * e⁻¹) (d + e * t) := by fun_prop
      have e1 : (d + e * t - d) * e⁻¹ = t := by field_simp; ring
      simpa only [ContinuousAt, e1] using this
    refine (hc.eventually h).mono fun u hu => ?_
    rwa [show d + e * ((u - d) * e⁻¹) = u by field_simp; ring] at hu
  simp only [key] at *
  casesm* _ ∧ _
  refine ⟨?_, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first | exact tr (by assumption) | tauto
  · refine ((h1.comp t hu).const_mul e⁻¹).congr_deriv ?_
    field_simp

theorem rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected_holds_real : rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected.HoldsForAllExponents .real :=
  rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected_holds_complex : rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_03Rule043LogOfLinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionCorrected_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
