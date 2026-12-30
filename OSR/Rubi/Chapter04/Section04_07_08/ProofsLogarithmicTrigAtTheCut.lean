module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
import OSR.Rubi.Chapter04.Section04_07_08.ProofsRules001To002WithPowersOfCosOrSinOfLinearInLogOfXInClosedForm
import OSR.Rubi.Chapter04.Section04_07_08.ProofsRules003To004WithPowersOfCosOrSinOfLinearInLogOfXByReduction
import OSR.Toolkit.LogarithmCutValues

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem pow_one_complex (a : ℂ) : PowerExtension.complex.pow a 1 = a := Complex.cpow_one a
private theorem pow_two_complex (a : ℂ) : PowerExtension.complex.pow a 2 = a ^ 2 := Complex.cpow_two a
private theorem pow_neg_one_complex (a : ℂ) : PowerExtension.complex.pow a (-1) = a⁻¹ := Complex.cpow_neg_one a

private theorem log_im_ne_zero_of_re_neg {v : ℂ} (h : v.re < 0) : (Complex.log v).im ≠ 0 := by
  have hv : v ≠ 0 := by rintro rfl; norm_num at h
  intro hl
  have he := congrArg Complex.re (Complex.exp_log hv)
  rw [Complex.exp_re, hl, Real.cos_zero, mul_one] at he
  exact (Real.exp_pos _).not_gt (he ▸ h)

private theorem not_holds_reduction_of_jump {r : CalculusRule} (env : String → ℂ) (t : ℂ)
    (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex env c)
    (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex r.varyingVariables
      (Function.update env r.x v) r.body) (Φ : String → ℂ → ℂ)
    (hΦ : ∀ i ∈ r.integrals, HasDerivAt (Φ i.1) (evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env r.x t) i.2) t)
    (hJ : ¬ ContinuousAt (fun v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x v) r.result) t)
    (hr : r.shape = .antiderivRec := by decide) : ¬ r.HoldsForAllExponents .complex := by
  intro h
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, hr] at h
  exact hJ ((h env hc t hF).2 Φ hΦ).2.continuousAt

/-- The same integer witness at `x=-1` refutes the all-exponent rule: the result jumps across the logarithm cut. -/
theorem rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction_not_holds_complex :
    ¬ rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.HoldsForAllExponents .complex := by
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.integrals.lookup h).map
        (evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine not_holds_reduction_of_jump (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction,  HasValueOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, pow_one_complex, pow_two_complex, pow_neg_one_complex, Complex.cpow_one, Complex.cpow_two, Complex.cpow_neg_one, evalWithPowers, FieldInterpretation.complex]
  · have hn : ∀ᶠ v : ℂ in 𝓝 (-1), v.re < 0 :=
      Complex.continuous_re.continuousAt.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hn, eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hneg hv
    have htr : Complex.sin (Complex.log v) ≠ 0 := by
      intro h
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
      apply log_im_ne_zero_of_re_neg hneg
      rw [hk]
      norm_cast
    norm_num [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, HasValueOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, pow_one_complex, pow_two_complex, pow_neg_one_complex, Complex.cpow_one, Complex.cpow_two, Complex.cpow_neg_one, evalWithPowers, FieldInterpretation.complex, hv]
    exact ⟨Or.inr ⟨1, by norm_num⟩, Or.inr ⟨htr, 2, by norm_num⟩⟩
  · simp only [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    norm_num [hΦd, List.lookup]
    exact hasDerivAt_mul_const _
  · have hfun : (fun v => evalWithPowers FieldInterpretation.complex PowerExtension.complex (assignmentWithIntegralValues (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ)
        (rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v) rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.result) = fun w => (fun w l => w * Complex.sin l ^ 2 * (2 ^ 2 + 1)⁻¹ - 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) w (Complex.log w) + (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) w := by
      funext w
      norm_num [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, pow_one_complex, pow_two_complex, pow_neg_one_complex, evalWithPowers, assignmentWithIntegralValues, FieldInterpretation.complex]
      ring
    simp only [show rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.x = "x" from rfl]
    rw [hfun]
    exact Toolkit.not_continuousAt_comp_log_add_of_jump (fun w l => w * Complex.sin l ^ 2 * (2 ^ 2 + 1)⁻¹ - 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) (by fun_prop) (by intro h; apply mul_ne_zero Section04_07_08.cos_real_pi_mul_I_ne_zero Section04_07_08.complex_sin_pi_mul_I_ne_zero; norm_num [Complex.sin_neg, Complex.cos_neg] at h; linear_combination (5 / 4 : ℂ) * h)
      (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) (by simp only [hΦd]; fun_prop)

/-- The same integer witness at `x=-1` refutes the all-exponent rule: the result jumps across the logarithm cut. -/
theorem rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction_not_holds_complex :
    ¬ rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.HoldsForAllExponents .complex := by
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.integrals.lookup h).map
        (evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine not_holds_reduction_of_jump (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction,  HasValueOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, pow_one_complex, pow_two_complex, pow_neg_one_complex, Complex.cpow_one, Complex.cpow_two, Complex.cpow_neg_one, evalWithPowers, FieldInterpretation.complex]
  · have hn : ∀ᶠ v : ℂ in 𝓝 (-1), v.re < 0 :=
      Complex.continuous_re.continuousAt.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hn, eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hneg hv
    have htr : Complex.cos (Complex.log v) ≠ 0 := by
      intro h
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h
      apply log_im_ne_zero_of_re_neg hneg
      rw [hk]
      norm_cast
    norm_num [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, HasValueOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, pow_one_complex, pow_two_complex, pow_neg_one_complex, Complex.cpow_one, Complex.cpow_two, Complex.cpow_neg_one, evalWithPowers, FieldInterpretation.complex, hv]
    exact ⟨Or.inr ⟨1, by norm_num⟩, Or.inr ⟨htr, 2, by norm_num⟩⟩
  · simp only [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    norm_num [hΦd, List.lookup]
    exact hasDerivAt_mul_const _
  · have hfun : (fun v => evalWithPowers FieldInterpretation.complex PowerExtension.complex (assignmentWithIntegralValues (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ)
        (rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v) rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.result) = fun w => (fun w l => w * Complex.cos l ^ 2 * (2 ^ 2 + 1)⁻¹ + 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) w (Complex.log w) + (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) w := by
      funext w
      norm_num [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, pow_one_complex, pow_two_complex, pow_neg_one_complex, evalWithPowers, assignmentWithIntegralValues, FieldInterpretation.complex]
    simp only [show rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.x = "x" from rfl]
    rw [hfun]
    exact Toolkit.not_continuousAt_comp_log_add_of_jump (fun w l => w * Complex.cos l ^ 2 * (2 ^ 2 + 1)⁻¹ + 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) (by fun_prop) (by intro h; apply mul_ne_zero Section04_07_08.cos_real_pi_mul_I_ne_zero Section04_07_08.complex_sin_pi_mul_I_ne_zero; norm_num [Complex.sin_neg, Complex.cos_neg] at h; linear_combination (-5 / 4 : ℂ) * h)
      (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) (by simp only [hΦd]; fun_prop)

/-- The same integer witness at `x=-1` refutes the all-exponent rule: the result jumps across the logarithm cut. -/
theorem rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm_not_holds_complex :
    ¬ rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.HoldsForAllExponents .complex := by
  intro h
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.varyingVariables
      (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) "x" v)
      rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    norm_num [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, HasValueOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, pow_one_complex, pow_two_complex, pow_neg_one_complex, Complex.cpow_one, Complex.cpow_two, Complex.cpow_neg_one, evalWithPowers, FieldInterpretation.complex, hv]
    exact Or.inr ⟨1, by norm_num⟩
  have hc := (h _ (by norm_num [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm,  HasValueOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, pow_one_complex, pow_two_complex, pow_neg_one_complex, Complex.cpow_one, Complex.cpow_two, Complex.cpow_neg_one, evalWithPowers, FieldInterpretation.complex]) (-1) hF).2.continuousAt
  apply not_continuousAt_comp_log_of_jump (fun w l => w * Complex.sin l * 2⁻¹ - w * Complex.cos l * 2⁻¹)
    (by fun_prop) (by
      intro h
      apply Section04_07_08.sin_real_pi_mul_I_ne_zero
      norm_num [Complex.sin_neg, Complex.cos_neg] at h
      linear_combination -h)
  convert hc using 1
  funext w
  norm_num [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, pow_one_complex, pow_two_complex, pow_neg_one_complex, evalWithPowers, FieldInterpretation.complex]
  ring

/-- The same integer witness at `x=-1` refutes the all-exponent rule: the result jumps across the logarithm cut. -/
theorem rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm_not_holds_complex :
    ¬ rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.HoldsForAllExponents .complex := by
  intro h
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.varyingVariables
      (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) "x" v)
      rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    norm_num [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, HasValueOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, pow_one_complex, pow_two_complex, pow_neg_one_complex, Complex.cpow_one, Complex.cpow_two, Complex.cpow_neg_one, evalWithPowers, FieldInterpretation.complex, hv]
    exact Or.inr ⟨1, by norm_num⟩
  have hc := (h _ (by norm_num [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm,  HasValueOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, pow_one_complex, pow_two_complex, pow_neg_one_complex, Complex.cpow_one, Complex.cpow_two, Complex.cpow_neg_one, evalWithPowers, FieldInterpretation.complex]) (-1) hF).2.continuousAt
  apply not_continuousAt_comp_log_of_jump (fun w l => w * Complex.cos l * 2⁻¹ + w * Complex.sin l * 2⁻¹)
    (by fun_prop) (by
      intro h
      apply Section04_07_08.sin_real_pi_mul_I_ne_zero
      norm_num [Complex.sin_neg, Complex.cos_neg] at h
      linear_combination -h)
  convert hc using 1
  funext w
  norm_num [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, pow_one_complex, pow_two_complex, pow_neg_one_complex, evalWithPowers, FieldInterpretation.complex]

end OSR.Rubi
