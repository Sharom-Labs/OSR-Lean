module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReduction with NeQ[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2], Power[p, 2]], Multiply[e, Power[Add[m, 1], 2]]], 0] (numerically checked) -/
def rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9072
  description := "rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReduction with NeQ[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2], Power[p, 2]], Multiply[e, Power[Add[m, 1], 2]]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:14" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#14"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.8 #14** with `b² d² n² p² + (m + 1)² ≠ 0`, `e ≠ 0` and `p > 1`, over ℝ: the
reduction of `(e x)^m cos(d (a + b log (c xⁿ)))^p`. -/
theorem rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.conditions rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.body
    rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.result rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW0 : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0)) (by simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] using h
  have hW1 : env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] using h
  have he0 : env "e" ≠ 0 := by
    intro h; apply hW1; rw [h]; ring
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hkp] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have h_p : env "p" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hq : 1 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : FieldInterpretation.real.lt ((((1 : ℤ)) : ℚ) : ℝ) ((q : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1 * 1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : intValue? (env "p" + -1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : intValue? (env "p" + -1 * 2) = some (q - 2) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2' : intValue? (env "p" + -2) = some (q - 2) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.body →
      (k < 0 → ¬env "e" * w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hkp, hq0] at h
    first | exact ⟨h.1, h.2.2⟩ | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1, h.1.2.2⟩ | exact ⟨fun hk => mul_ne_zero (h.1 hk).1 (h.1 hk).2, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw' := hw
    simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hkp, hq0] at hw'
    simp [Defined, eval, FieldInterpretation.real, hkm, hkn, ep2, ep2', hq2]
    exact hw'
  · filter_upwards [hF] with w hw
    have hw' := hw
    simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hkp, hq0] at hw'
    simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkn, hkp, e1, ep1, ep1', h2, hm1, hq0, hq1]
    obtain ⟨hE, hpos⟩ := hD w hw
    refine ⟨⟨⟨fun h => ?_, fun h hw0 => ?_, hpos⟩, hW1⟩, hW0⟩
    · have h' := hE (by omega)
      exact ⟨fun h0 => h' (by rw [h0]; ring), fun h0 => h' (by rw [h0]; ring)⟩
    · rw [hw0, zero_zpow j (by omega), mul_zero] at hpos
      exact lt_irrefl 0 hpos
  · simp only [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hE, hpos⟩ := hD t hF.self_of_nhds
    have hEt : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hE h)
      · exact Or.inr (by omega)
    have hEt1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hEt with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ k * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, hkn, ep2, ep2']
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.body = (env "e" * t) ^ k * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ q := by
      simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkn, hkp]
    set W1 := (env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2)⁻¹ with hW1_def
    set W0 := (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2)⁻¹ with hW0_def
    have hU1 : (env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2) * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hW1
    have hU0 : (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2) * W0 = 1 := by rw [hW0_def]; exact mul_inv_cancel₀ hW0
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => (env "m" + 1) * (env "e" * w) ^ (k + 1) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) ^ q * W1 +
          (env "b" * env "d" * env "n" * env "p") * (env "e" * w) ^ (k + 1) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) ^ (q - 1) * W1 +
          env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * W0 * Φ "I1" w := by
      funext w
      simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkn, hkp, e1, ep1, ep1', h2, hm1, hW1_def, hW0_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlog : HasDerivAt (fun w => Real.log (env "c" * w ^ j)) ((j : ℝ) / t) t :=
      Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ : t * ((j : ℝ) / t) = j := mul_intCast_div_self_of_monomial_pos _ t j hpos
    have hu : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_cos _).comp t hu
    have hNd := (Real.hasDerivAt_sin _).comp t hu
    have hY : HasDerivAt (fun w => (env "e" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "e" * t) ^ (k + 1 - 1) * (env "e" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hEt1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine (((((hY.const_mul (env "m" + 1)).mul hMq).mul_const W1).add ((((hY.const_mul (env "b" * env "d" * env "n" * env "p")).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ'.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * W0))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have hY1 : (env "e" * t) ^ (k + 1) = (env "e" * t) ^ k * (env "e" * t) := Toolkit.zpow_add_one_of _ _ hEt
    have hM0 : Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ q = Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), ← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hM1 : Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 1) = Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [show q - 1 - 1 = q - 2 by ring, hY1, hM0, hM1]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) = R
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W1 W0
    simp only [h_m, h_n, h_p] at hU1 hU0 ⊢
    push_cast
    linear_combination (Em*R*W1*env "b"*env "d"*env "e"*(q : ℝ)*(C^2*env "b"*env "d"*(j : ℝ) - C*S*(k : ℝ) - C*S - S^2*env "b"*env "d"*(j : ℝ)*(q : ℝ) + S^2*env "b"*env "d"*(j : ℝ))) * hZ + (-Em*R*W1*env "b"^2*env "d"^2*env "e"*(j : ℝ)^2*(q : ℝ)*((q : ℝ) - 1)) * hpt + (Em*R*(C^2 + W0*env "b"^2*env "d"^2*(j : ℝ)^2*(q : ℝ) + W0*(k : ℝ)^2 + 2*W0*(k : ℝ) + W0 - 1)) * hU1 + (-Em*R*(W1*env "b"^2*env "d"^2*env "e"*(j : ℝ)^2*(q : ℝ) + W1*env "e"*(k : ℝ)^2 + 2*W1*env "e"*(k : ℝ) + W1*env "e" - 1)) * hU0

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.8 #14: lowering `p` by 2. -/
theorem rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.body rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.result
      rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d * (a + b * I.ln (c * P.pow x n)))) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d * (a + b * I.ln (c * P.pow x n)))) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.cos (d * (a + b * I.ln (c * P.pow v n)))) hb4.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cos _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sin _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.cos (d * (a + b * I.ln (c * P.pow v n)))) hd3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cos _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p / (I.cos (d * (a + b * I.ln (c * P.pow t n)))) ^
    1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p / (I.cos (d * (a + b * I.ln (c * P.pow t n)))) ^
    2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.sq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.sin (d * (a + b * I.ln (c * P.pow t n))) = sn1 at *
  generalize I.cos (d * (a + b * I.ln (c * P.pow t n))) = cs1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

/-! Substitutions `y = c x ^ n` and `y = ln (c x ^ n)` with a factor -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real
  (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (evalWithPowers_ne_zero_of_condition (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

theorem rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitution .real :=
  LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real
  (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (evalWithPowers_ne_zero_of_condition (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

end

end OSR.Rubi
