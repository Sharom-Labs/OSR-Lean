module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Semantics
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MonomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem Section04_07_08.complex_sin_pi_mul_I_ne_zero : Complex.sin (Real.pi * Complex.I) ≠ 0 := by
  rw [Complex.sin_mul_I, ← Complex.ofReal_sinh]
  exact mul_ne_zero (by exact_mod_cast (Real.sinh_pos_iff.2 Real.pi_pos).ne') Complex.I_ne_zero

theorem Section04_07_08.cos_real_pi_mul_I_ne_zero : Complex.cos (Real.pi * Complex.I) ≠ 0 := by
  rw [Complex.cos_mul_I, ← Complex.ofReal_cosh]
  exact_mod_cast (Real.cosh_pos Real.pi).ne'

/-- complex: counterexample at the branch cut of the principal logarithm: at p = 2, b = c = d = n = 1, a = 0 the integrand sin²(log x) is defined near x = -1, but the result jumps by 4 cos(π i) sin(π i)/5 ≠ 0 across the cut (Lean theorem sinPowLog_counterexample_complex). -/
theorem rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.conditions rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.body rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.result
    rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.integrals.lookup h).map
        (eval FieldInterpretation.complex (Function.update (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_reductionHolds_of_result_not_continuousAt (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, hv]
  · simp only [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval FieldInterpretation.complex (assignmentWithIntegralValues (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ)
        (rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v) rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.result) = fun w => (fun w l => w * Complex.sin l ^ 2 * (2 ^ 2 + 1)⁻¹ - 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) w (Complex.log w) + (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) w := by
      funext w
      simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Toolkit.intValue_complex_two_add_neg_one]
      try ring
    rw [hfun]
    exact Toolkit.not_continuousAt_comp_log_add_of_jump (fun w l => w * Complex.sin l ^ 2 * (2 ^ 2 + 1)⁻¹ - 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) (by fun_prop) (by intro h; apply mul_ne_zero Section04_07_08.cos_real_pi_mul_I_ne_zero Section04_07_08.complex_sin_pi_mul_I_ne_zero; simp [Complex.sin_neg, Complex.cos_neg] at h; linear_combination (5 / 4 : ℂ) * h)
      (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) (by simp only [hΦd]; fun_prop)

/-- complex: counterexample at the branch cut of the principal logarithm: at p = 2, b = c = d = n = 1, a = 0 the integrand cos²(log x) is defined near x = -1, but the result jumps by 4 cos(π i) sin(π i)/5 ≠ 0 across the cut (Lean theorem cosPowLog_counterexample_complex). -/
theorem rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.conditions rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.body rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.result
    rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.integrals.lookup h).map
        (eval FieldInterpretation.complex (Function.update (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_reductionHolds_of_result_not_continuousAt (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, hv]
  · simp only [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval FieldInterpretation.complex (assignmentWithIntegralValues (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ)
        (rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v) rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.result) = fun w => (fun w l => w * Complex.cos l ^ 2 * (2 ^ 2 + 1)⁻¹ + 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) w (Complex.log w) + (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) w := by
      funext w
      simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Toolkit.intValue_complex_two_add_neg_one]
      try ring
    rw [hfun]
    exact Toolkit.not_continuousAt_comp_log_add_of_jump (fun w l => w * Complex.cos l ^ 2 * (2 ^ 2 + 1)⁻¹ + 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) (by fun_prop) (by intro h; apply mul_ne_zero Section04_07_08.cos_real_pi_mul_I_ne_zero Section04_07_08.complex_sin_pi_mul_I_ne_zero; simp [Complex.sin_neg, Complex.cos_neg] at h; linear_combination (-5 / 4 : ℂ) * h)
      (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) (by simp only [hΦd]; fun_prop)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- `∫ sin(d (a + b log(c xⁿ)))^p` reduces to `p - 2`, for an integer `p ≥ 2`, over ℝ. -/
theorem rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction_holds_real_integer_exponents : rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.conditions rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.body
    rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.result rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.integrals
  intro env hc t hF
  have hgp := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction])
  have hK := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2))
    (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1))
    (.int 0)) (by simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction])
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgp
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hK
  rcases hkp : intValue? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn] at h
  have hp : 1 < p := by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp] at hgp; exact_mod_cast hgp
  have hp1 : intValue? (env "p" + -1) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp]; push_cast; ring)
  have hp2 : intValue? (env "p" + -2) = some (p - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp]; push_cast; ring)
  have hpn : ¬ p < 0 := by omega
  have hp1n : ¬ p - 1 < 0 := by omega
  have hp2n : ¬ p - 2 < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.body →
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n := by
    intro w h
    simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn, hkp, hpn] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkn, hp2, hp2n]
    exact ⟨h1, h1'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hkp, hpn, hp1, hp1n, h2, hm1, hK]
    try exact ⟨h1, h1'⟩
  · simp only [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨-, hc0⟩ := hD t hF.self_of_nhds
    set U : ℝ → ℝ := fun w => env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ n)) with hUdef
    have hU : HasDerivAt U (env "d" * (env "b" * ((n : ℝ) / t))) t :=
      (((Toolkit.hasDerivAt_log_monomial _ t n hc0).const_mul _).const_add _).const_mul _
    have hS : HasDerivAt (fun w => Real.sin (U w)) (Real.cos (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_sin _).comp t hU
    have hC : HasDerivAt (fun w => Real.cos (U w)) (-Real.sin (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_cos _).comp t hU
    have hSp := (hasDerivAt_zpow p (Real.sin (U t)) (Or.inr (by omega))).comp t hS
    have hSp1 := (hasDerivAt_zpow (p - 1) (Real.sin (U t)) (Or.inr (by omega))).comp t hS
    set K := env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 with hKdef
    have key := ((((hasDerivAt_id t).mul hSp).mul_const K⁻¹).add
      (((((hasDerivAt_id t).const_mul (-1 * env "b" * env "d" * env "n" * env "p")).mul hC).mul
        hSp1).mul_const K⁻¹)).add
      (hΦ.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * K⁻¹))
    convert key using 1
    · funext w
      simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkn, hkp, hp1, h2, hm1, hUdef, hKdef]
    · simp [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, eval, FieldInterpretation.real, hkn, hkp, hp2, h2, hm1, hUdef, hKdef]
      have e1 := Toolkit.mul_intCast_div_self_of_monomial_pos _ t n hc0
      have hKne : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 ≠ 0 := hK
      have hI := mul_inv_cancel₀ hKne
      rw [Toolkit.eq_intCast_of_intValue_eq_some hkn, Toolkit.eq_intCast_of_intValue_eq_some hkp] at hI ⊢
      generalize ((env "b" ^ 2 * env "d" ^ 2 * (n : ℝ) ^ 2 * (p : ℝ) ^ 2 + 1)⁻¹) = J at hI ⊢
      have hpy := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n)))
      generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = S at hpy ⊢
      generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = C at hpy ⊢
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = (j : ℤ) + 2 := ⟨(p - 2).toNat, by omega⟩
      rw [show ((j : ℤ) + 2) = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 2 = (j : ℤ) by push_cast; ring] at *
      simp only [zpow_natCast] at *
      push_cast at *
      set X := env "d" * env "b"
      set q : ℝ := (j : ℝ) + 2
      linear_combination (-(S ^ (j + 2))) * hI +
        (-J * (q * X * S ^ (j + 1) * C + X ^ 2 * n * q * S ^ (j + 2) -
          X ^ 2 * n * q * (q - 1) * C ^ 2 * S ^ j)) * e1 +
        (J * X ^ 2 * n ^ 2 * q * (q - 1) * S ^ j) * hpy

/-- `∫ cos(d (a + b log(c xⁿ)))^p` reduces to `p - 2`, for an integer `p ≥ 2`, over ℝ. -/
theorem rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction_holds_real_integer_exponents : rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.conditions rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.body
    rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.result rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.integrals
  intro env hc t hF
  have hgp := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction])
  have hK := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2))
    (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1))
    (.int 0)) (by simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction])
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgp
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hK
  rcases hkp : intValue? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn] at h
  have hp : 1 < p := by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp] at hgp; exact_mod_cast hgp
  have hp1 : intValue? (env "p" + -1) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp]; push_cast; ring)
  have hp2 : intValue? (env "p" + -2) = some (p - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp]; push_cast; ring)
  have hpn : ¬ p < 0 := by omega
  have hp1n : ¬ p - 1 < 0 := by omega
  have hp2n : ¬ p - 2 < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.body →
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n := by
    intro w h
    simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn, hkp, hpn] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkn, hp2, hp2n]
    exact ⟨h1, h1'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hkp, hpn, hp1, hp1n, h2, hm1, hK]
    try exact ⟨h1, h1'⟩
  · simp only [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨-, hc0⟩ := hD t hF.self_of_nhds
    set U : ℝ → ℝ := fun w => env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ n)) with hUdef
    have hU : HasDerivAt U (env "d" * (env "b" * ((n : ℝ) / t))) t :=
      (((Toolkit.hasDerivAt_log_monomial _ t n hc0).const_mul _).const_add _).const_mul _
    have hS : HasDerivAt (fun w => Real.sin (U w)) (Real.cos (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_sin _).comp t hU
    have hC : HasDerivAt (fun w => Real.cos (U w)) (-Real.sin (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_cos _).comp t hU
    have hSp := (hasDerivAt_zpow p (Real.cos (U t)) (Or.inr (by omega))).comp t hC
    have hSp1 := (hasDerivAt_zpow (p - 1) (Real.cos (U t)) (Or.inr (by omega))).comp t hC
    set K := env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 with hKdef
    have key := ((((hasDerivAt_id t).mul hSp).mul_const K⁻¹).add
      (((((hasDerivAt_id t).const_mul (env "b" * env "d" * env "n" * env "p")).mul hSp1).mul
        hS).mul_const K⁻¹)).add
      (hΦ.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * K⁻¹))
    convert key using 1
    · funext w
      simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkn, hkp, hp1, h2, hm1, hUdef, hKdef]
    · simp [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, eval, FieldInterpretation.real, hkn, hkp, hp2, h2, hm1, hUdef, hKdef]
      have e1 := Toolkit.mul_intCast_div_self_of_monomial_pos _ t n hc0
      have hKne : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 ≠ 0 := hK
      have hI := mul_inv_cancel₀ hKne
      rw [Toolkit.eq_intCast_of_intValue_eq_some hkn, Toolkit.eq_intCast_of_intValue_eq_some hkp] at hI ⊢
      generalize ((env "b" ^ 2 * env "d" ^ 2 * (n : ℝ) ^ 2 * (p : ℝ) ^ 2 + 1)⁻¹) = J at hI ⊢
      have hpy := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n)))
      generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = S at hpy ⊢
      generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = C at hpy ⊢
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = (j : ℤ) + 2 := ⟨(p - 2).toNat, by omega⟩
      rw [show ((j : ℤ) + 2) = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 2 = (j : ℤ) by push_cast; ring] at *
      simp only [zpow_natCast] at *
      push_cast at *
      set X := env "d" * env "b"
      set q : ℝ := (j : ℝ) + 2
      linear_combination (-(C ^ (j + 2))) * hI +
        (-J * (-(q * X * C ^ (j + 1) * S) + X ^ 2 * n * q * C ^ (j + 2) -
          X ^ 2 * n * q * (q - 1) * S ^ 2 * C ^ j)) * e1 +
        (J * X ^ 2 * n ^ 2 * q * (q - 1) * C ^ j) * hpy

end

end OSR.Rubi
