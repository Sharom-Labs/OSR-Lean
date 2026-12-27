module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules001To051
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction with NeQ[Multiply[g, Add[m, 1]], 0]; NeQ[Add[m, 1], 0] (numerically checked) -/
def rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q"))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "q")) (.var "r")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "r", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  priority := 9077
  description := "rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction with NeQ[Multiply[g, Add[m, 1]], 0]; NeQ[Add[m, 1], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:28" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#28"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.5 #28** with `g (m + 1) ≠ 0`, `p > 0` and `q > 0`, over ℝ: integration by parts, from
`x (n/x) = n` and `x (r/x) = r`. -/
theorem rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.conditions rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.body
    rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.result rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : env "g" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : env "m" + 1 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate])
  have hgq := hc (.gt (.var "q") (.int 0)) (by simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkq] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkq, hkn] at h
  rcases hkr : intValue? (env "r") with _ | rr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkq, hkn, hkr] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have h_p : env "p" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have h_q : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have h_r : env "r" = (rr : ℝ) := (intValue?_eq_some_iff _ _).1 hkr
  have hi : 0 < i := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgp
    rw [h_p] at hgp; exact_mod_cast hgp
  have hl : 0 < l := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
    rw [h_q] at hgq; exact_mod_cast hgq
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : intValue? (env "p" + -1 * 1) = some (i - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have e2' : intValue? (env "p" + -1) = some (i - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have e3 : intValue? (env "q" + -1 * 1) = some (l - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have e3' : intValue? (env "q" + -1) = some (l - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.body →
      ((k < 0 → ¬env "g" = 0 ∧ ¬w = 0) ∧
        ((j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j) ∧ (i < 0 → ¬(env "a" + env "b" * Real.log (env "c" * w ^ j)) = 0)) ∧
      ((rr < 0 → ¬w = 0) ∧ 0 < env "f" * w ^ rr) ∧ (l < 0 → ¬(env "d" + env "e" * Real.log (env "f" * w ^ rr)) = 0) := by
    intro w h
    simpa [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkq, hkn, hkr] using h
  have hW1' := hW1
  simp only [ne_eq, mul_eq_zero, not_or] at hW1'
  refine ⟨fun i' hi' => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkp, hkq, hkn, hkr, e2, e2', e3, e3']
      first
        | exact ⟨⟨h1, h2, h3⟩, h4, fun h => absurd h (by omega)⟩
        | exact ⟨⟨h1, h2, fun h => absurd h (by omega)⟩, h4, h5⟩
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkp, hkq, hkn, hkr, e1, hm1]
    first
      | exact ⟨⟨⟨fun h => h1 (by omega), h2, h3⟩, h4, h5⟩, hW1'⟩
      | exact ⟨⟨⟨⟨fun h => h1 (by omega), h2, h3⟩, h4, h5⟩, hW1'⟩, hW2⟩
  · simp only [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨⟨hk0, ⟨-, hc0⟩, -⟩, ⟨-, hf0⟩, -⟩ := hD t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ i * (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ (l - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkp, hkn, hkr, e3, e3']
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (i - 1) * (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ l) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, hkn, hkr, e2, e2']
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.body = (env "g" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ i * (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ l := by
      simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkp, hkq, hkn, hkr]
    set u1 := (env "g" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "m" + 1)⁻¹ with hu2_def
    have hU1 : env "g" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => (env "g" * w) ^ (k + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) ^ i * (env "d" + env "e" * Real.log (env "f" * w ^ rr)) ^ l * u1 + -1 * env "e" * env "q" * env "r" * u2 * Φ "I1" w +
          -1 * env "b" * env "n" * env "p" * u2 * Φ "I2" w := by
      funext w
      simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkp, hkq, hkn, hkr, e1, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hz : (env "g" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hz0 : (env "g" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hd2 : HasDerivAt (fun w => (env "d" + env "e" * Real.log (env "f" * w ^ rr))) (env "e" * ((rr : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t rr hf0).const_mul _).const_add _
    have hGd : HasDerivAt (fun w => (env "g" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "g" * t) ^ (k + 1 - 1) * (env "g" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "g"))
    have hAd := (hasDerivAt_zpow i _ (Or.inr hi.le)).comp t hd1
    have hBd := (hasDerivAt_zpow l _ (Or.inr hl.le)).comp t hd2
    refine ((((hGd.mul hAd).mul hBd).mul_const u1).add (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    have hAi : (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ i = (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (i - 1) * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have hBl : (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ l = (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ (l - 1) * (env "d" + env "e" * Real.log (env "f" * t ^ rr)) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [Toolkit.zpow_add_one_of _ _ hz0, hAi, hBl]
    have htX1 := mul_intCast_div_self_of_monomial_pos _ t j hc0
    have htX2 := mul_intCast_div_self_of_monomial_pos _ t rr hf0
    generalize (env "g" * t) ^ k = P
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (i - 1) = Ya
    generalize (env "d" + env "e" * Real.log (env "f" * t ^ rr)) ^ (l - 1) = Yb
    generalize Real.log (env "c" * t ^ j) = L1 at htX1 ⊢
    generalize Real.log (env "f" * t ^ rr) = L2 at htX2 ⊢
    generalize (j : ℝ) / t = X1 at htX1 ⊢
    generalize (rr : ℝ) / t = X2 at htX2 ⊢
    clear_value u1 u2
    simp only [h_m, h_p, h_q, h_n, h_r] at hU1 hU2 ⊢
    push_cast
    linear_combination
      (P * Ya * (env "a" + env "b" * L1) * Yb * (env "d" + env "e" * L2) +
        (P * Ya * Yb * (env "d" + env "e" * L2) * env "b" * (i : ℝ) * (j : ℝ) +
          P * Ya * (env "a" + env "b" * L1) * Yb * env "e" * (l : ℝ) * (rr : ℝ)) * u2) * hU1 -
      ((P * Ya * Yb * (env "d" + env "e" * L2) * env "b" * (i : ℝ) * (j : ℝ) +
          P * Ya * (env "a" + env "b" * L1) * Yb * env "e" * (l : ℝ) * (rr : ℝ)) * env "g" * u1) * hU2 +
      (P * Ya * Yb * (env "d" + env "e" * L2) * env "b" * (i : ℝ) * env "g" * u1) * htX1 +
      (P * Ya * (env "a" + env "b" * L1) * Yb * env "e" * (l : ℝ) * env "g" * u1) * htX2

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.5 #29: rewriting as the same integral. -/
theorem rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated.conditions
      rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated.body rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated.result
      rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated_holds_real : rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated_holds_complex : rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_01_05Rule040XPowerTimesTwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.5 #28: splitting into two integrals. -/
theorem rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.result
      rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, hbf⟩, hbg⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := lc.ln_ne _ hbf.self_of_nhds
  have hbg0 := K.ne_zero _ _ hbg.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * I.ln (f * P.pow x r)) (q + (-1)) :=
    hbg.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.ln (c * P.pow v n)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + e * I.ln (f * P.pow v r)) hbg.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => f * P.pow v r) (lc.ln _ hbf.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbe.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * I.ln (f * P.pow t r)) (q + (-1)) = P.pow (d + e * I.ln (f * P.pow t r))
    q / (d + e * I.ln (f * P.pow t r)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbg0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbg0)).symm
  have hp2 : P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = P.pow (a + b * I.ln (c * P.pow t n))
    p / (a + b * I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (g * t) (m + 1) = P.pow (g * t) m * (g * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbg hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (d + e * I.ln (f * P.pow t r)) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = W2 at *
  generalize P.pow (d + e * I.ln (f * P.pow t r)) q = W3 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W4 at *
  generalize P.pow (g * t) (m + 1) = W5 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize I.ln (f * P.pow t r) = ln2 at *
  generalize P.pow (g * t) m = W6 at *
  generalize P.pow t n = W7 at *
  generalize P.pow t r = W8 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hz7 : d + e * ln2 = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4 hz7
  grind

theorem rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

end

end OSR.Rubi
