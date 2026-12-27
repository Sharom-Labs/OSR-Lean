module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.SampleValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_07_08.string_a_ne_x : ("a" : String) ≠ "x" := by decide

theorem Section04_07_08.string_b_ne_x : ("b" : String) ≠ "x" := by decide

theorem Section04_07_08.string_d_ne_x : ("d" : String) ≠ "x" := by decide

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology

theorem rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm_holds_real_integer_exponents : rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.conditions rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.body rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.result
  intro env _ t hF
  rcases hk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, string_n_ne_x, hk] at h
  have hn : env "n" = k := (intValue?_eq_some_iff _ _).1 hk
  have hK : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1 ≠ 0 := by positivity
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.body ↔
      (k < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ k := by
    intro w
    simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, string_c_ne_x, string_n_ne_x, hk]
  have hDG : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.body →
      Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.result := by
    intro w hw
    have h := (hD w).1 hw
    simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, Section04_07_08.string_b_ne_x, string_c_ne_x, Section04_07_08.string_d_ne_x, string_n_ne_x, hk, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one,
      hK]
    exact h
  have hE : ∀ w, eval FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.result =
      w * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ +
        -1 * env "b" * env "d" * env "n" * w *
          Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ := by
    intro w
    simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.real, Section04_07_08.string_a_ne_x, Section04_07_08.string_b_ne_x, string_c_ne_x, Section04_07_08.string_d_ne_x, string_n_ne_x, hk, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
  have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.body =
      Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ k))) := by
    simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.real, Section04_07_08.string_a_ne_x, Section04_07_08.string_b_ne_x, string_c_ne_x, Section04_07_08.string_d_ne_x, string_n_ne_x, hk]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w hw
  · obtain ⟨hk0, hpos⟩ := (hD t).1 hF.self_of_nhds
    have hne : t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    rw [hEF, funext hE]
    have hlog := ((hasDerivAt_zpow k t hne).const_mul (env "c")).log hpos.ne'
    have hU := ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have h1 := ((hasDerivAt_id' t).mul hU.sin).mul_const
      (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    have h2 := (((hasDerivAt_id' t).const_mul (-1 * env "b" * env "d" * env "n")).mul
      hU.cos).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    refine (h1.add h2).congr_deriv ?_
    rw [hn] at hK ⊢
    rcases eq_or_ne k 0 with rfl | hk1
    · simp
    · have ht : t ≠ 0 := by
        rcases hne with h | h
        · exact h
        · intro h0
          subst h0
          rw [zero_zpow k hk1, mul_zero] at hpos
          exact lt_irrefl 0 hpos
      have hc : env "c" ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hz : t ^ k ≠ 0 := zpow_ne_zero k ht
      rw [zpow_sub_one₀ ht]
      field_simp
      ring

theorem rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm_holds_real_integer_exponents : rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.conditions rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.body rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.result
  intro env _ t hF
  rcases hk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, string_n_ne_x, hk] at h
  have hn : env "n" = k := (intValue?_eq_some_iff _ _).1 hk
  have hK : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1 ≠ 0 := by positivity
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.body ↔
      (k < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ k := by
    intro w
    simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, string_c_ne_x, string_n_ne_x, hk]
  have hDG : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.body →
      Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.result := by
    intro w hw
    have h := (hD w).1 hw
    simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, Section04_07_08.string_b_ne_x, string_c_ne_x, Section04_07_08.string_d_ne_x, string_n_ne_x, hk, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one,
      hK]
    exact h
  have hE : ∀ w, eval FieldInterpretation.real (Function.update env "x" w) rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.result =
      w * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ +
        env "b" * env "d" * env "n" * w *
          Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ := by
    intro w
    simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.real, Section04_07_08.string_a_ne_x, Section04_07_08.string_b_ne_x, string_c_ne_x, Section04_07_08.string_d_ne_x, string_n_ne_x, hk, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
  have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.body =
      Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ k))) := by
    simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.real, Section04_07_08.string_a_ne_x, Section04_07_08.string_b_ne_x, string_c_ne_x, Section04_07_08.string_d_ne_x, string_n_ne_x, hk]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w hw
  · obtain ⟨hk0, hpos⟩ := (hD t).1 hF.self_of_nhds
    have hne : t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    rw [hEF, funext hE]
    have hlog := ((hasDerivAt_zpow k t hne).const_mul (env "c")).log hpos.ne'
    have hU := ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have h1 := ((hasDerivAt_id' t).mul hU.cos).mul_const
      (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    have h2 := (((hasDerivAt_id' t).const_mul (env "b" * env "d" * env "n")).mul
      hU.sin).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    refine (h1.add h2).congr_deriv ?_
    rw [hn] at hK ⊢
    rcases eq_or_ne k 0 with rfl | hk1
    · simp
    · have ht : t ≠ 0 := by
        rcases hne with h | h
        · exact h
        · intro h0
          subst h0
          rw [zero_zpow k hk1, mul_zero] at hpos
          exact lt_irrefl 0 hpos
      have hc : env "c" ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hz : t ^ k ≠ 0 := zpow_ne_zero k ht
      rw [zpow_sub_one₀ ht]
      field_simp
      ring

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology

theorem Section04_07_08.sin_real_pi_mul_I_ne_zero : Complex.sin (Real.pi * Complex.I) ≠ 0 := by
  rw [Complex.sin_mul_I, ← Complex.ofReal_sinh]
  exact mul_ne_zero (by exact_mod_cast (Real.sinh_pos_iff.2 Real.pi_pos).ne') Complex.I_ne_zero

/-- **Counterexample** over ℂ to `∫ sin(d (a + b log(c xⁿ)))`, at `a = 0`,
`b = c = d = n = 1` and `x = -1`. -/
theorem rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.Holds .complex := by
  show ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.conditions rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.body rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.result
  intro h
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), Defined FieldInterpretation.complex
      (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) "x" v)
      rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_one, hv]
  have hc := (h _ (by simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_two]) (-1) hF).2.continuousAt
  apply not_continuousAt_comp_log_of_jump (fun w l => w * Complex.sin l * 2⁻¹ - w * Complex.cos l * 2⁻¹)
    (by fun_prop) (by
      intro h
      apply Section04_07_08.sin_real_pi_mul_I_ne_zero
      simp [Complex.sin_neg, Complex.cos_neg] at h
      linear_combination -h)
  convert hc using 1
  funext w
  simp [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.complex, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  ring

/-- **Counterexample** over ℂ to `∫ cos(d (a + b log(c xⁿ)))`, at the same
point. -/
theorem rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm_not_holds_complex_integer_exponents : ¬ rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.Holds .complex := by
  show ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.conditions rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.body rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.result
  intro h
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), Defined FieldInterpretation.complex
      (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) "x" v)
      rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_one, hv]
  have hc := (h _ (by simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_two]) (-1) hF).2.continuousAt
  apply not_continuousAt_comp_log_of_jump (fun w l => w * Complex.cos l * 2⁻¹ + w * Complex.sin l * 2⁻¹)
    (by fun_prop) (by
      intro h
      apply Section04_07_08.sin_real_pi_mul_I_ne_zero
      simp [Complex.sin_neg, Complex.cos_neg] at h
      linear_combination -h)
  convert hc using 1
  funext w
  simp [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, eval, FieldInterpretation.complex, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  ring

end

end OSR.Rubi
