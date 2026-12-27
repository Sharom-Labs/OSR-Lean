module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules018To033OfTwoPowersOfSinOrCos
import OSR.Toolkit.LogarithmDerivatives
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! Variants of rules in section 4.7.4 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi04_07_04Rule024CosOverSqrtSinClosedForm` with a change: ln(u) becomes ln|u|. Without it: the printed result contains
ln(cos(a + b x) + sin(a + b x) + √sin(c + d x)), which has no value over ℝ where that sum is
negative, although the integrand has one. -/
def rubi04_07_04Rule024CosOverSqrtSinClosedFormCorrected : CalculusRule := {rubi04_07_04Rule024CosOverSqrtSinClosedForm with
  id := rubi04_07_04Rule024CosOverSqrtSinClosedForm.id ++ "Corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .arcsin (.app2 .add (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.app2 .add (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .root (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))))) (.pow (.var "d") (.int (-1)))))}

theorem rubi04_07_04Rule024CosOverSqrtSinClosedFormCorrected_holds_real : rubi04_07_04Rule024CosOverSqrtSinClosedFormCorrected.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_07_04Rule024CosOverSqrtSinClosedFormCorrected.conditions rubi04_07_04Rule024CosOverSqrtSinClosedFormCorrected.body rubi04_07_04Rule024CosOverSqrtSinClosedFormCorrected.result
  intro env hcs t hF
  have hcs' : env "b" * env "c" + -(env "a" * env "d") = 0 ∧ env "d" * (env "b")⁻¹ = 2 ∧
      env "b" ≠ 0 := by
    simp [rubi04_07_04Rule024CosOverSqrtSinClosedForm, rubi04_07_04Rule024CosOverSqrtSinClosedFormCorrected, ConditionHoldsWithPowers, rubi04_07_04Rule024CosOverSqrtSinClosedFormCorrected, rubi04_07_04Rule024CosOverSqrtSinClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] at hcs
    tauto
  obtain ⟨h1, h2, hb⟩ := hcs'
  generalize ea : env "a" = a at *
  generalize eb : env "b" = b at *
  have hd : env "d" = 2 * b := by field_simp at h2; linarith
  have hc : env "c" = 2 * a := mul_left_cancel₀ hb (by rw [hd] at h1; linear_combination h1)
  have hs : ∀ᶠ v in 𝓝 t, 0 < Real.sin (2 * (a + b * v)) := hF.mono fun v hv => by
    have e : 2 * (a + b * v) = 2 * a + 2 * b * v := by ring
    simp [rubi04_07_04Rule024CosOverSqrtSinClosedFormCorrected, rubi04_07_04Rule024CosOverSqrtSinClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, hc, hd] at hv
    rw [e]
    exact lt_of_le_of_ne hv.1 fun h => hv.2 (by rw [← h, Real.sqrt_zero])
  have eG : ∀ v, evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) rubi04_07_04Rule024CosOverSqrtSinClosedFormCorrected.result =
      -Real.arcsin (Real.cos (a + b * v) - Real.sin (a + b * v)) * (2 * b)⁻¹ +
        Real.log (Real.cos (a + b * v) + Real.sin (a + b * v) + √(Real.sin (2 * (a + b * v)))) *
          (2 * b)⁻¹ := fun v => by
    have e : 2 * (a + b * v) = 2 * a + 2 * b * v := by ring
    rw [e]
    simp [rubi04_07_04Rule024CosOverSqrtSinClosedFormCorrected, rubi04_07_04Rule024CosOverSqrtSinClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, hc, hd, ea, eb, sub_eq_add_neg]
  have eF : evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" t) rubi04_07_04Rule024CosOverSqrtSinClosedFormCorrected.body =
      Real.cos (a + b * t) * (√(Real.sin (2 * (a + b * t))))⁻¹ := by
    have e : 2 * (a + b * t) = 2 * a + 2 * b * t := by ring
    rw [e]
    simp [rubi04_07_04Rule024CosOverSqrtSinClosedFormCorrected, rubi04_07_04Rule024CosOverSqrtSinClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, hc, hd, ea, eb]
  refine ⟨hs.mono fun v hv => ?_, ?_⟩
  · have h3 := (hasDerivAt_log_cos_add_sin_add_sqrt_sin_two_mul hv).1
    have h4 : -1 ≤ Real.cos (a + b * v) - Real.sin (a + b * v) ∧
        Real.cos (a + b * v) - Real.sin (a + b * v) ≤ 1 := by
      refine abs_le.1 (abs_le_one_iff_mul_self_le_one.2 ?_)
      rw [Real.sin_two_mul] at hv
      nlinarith [Real.sin_sq_add_cos_sq (a + b * v)]
    have e : 2 * (a + b * v) = 2 * a + 2 * b * v := by ring
    rw [e] at h3 hv
    simp [rubi04_07_04Rule024CosOverSqrtSinClosedFormCorrected, rubi04_07_04Rule024CosOverSqrtSinClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, hc, hd, ea, eb, sub_eq_add_neg] at h3 h4 ⊢
    exact ⟨⟨h4, hb⟩, ⟨hv.le, h3⟩, hb⟩
  · have dp : HasDerivAt (fun v => a + b * v) b t := by
      simpa using ((hasDerivAt_id' t).const_mul b).const_add a
    have ht := hs.self_of_nhds
    simp only [eG]
    rw [eF]
    refine ((((hasDerivAt_arcsin_cos_sub_sin ht).comp t dp).neg.mul_const (2 * b)⁻¹).add
      (((hasDerivAt_log_cos_add_sin_add_sqrt_sin_two_mul ht).2.comp t dp).mul_const (2 * b)⁻¹)).congr_deriv ?_
    field_simp
    ring

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi04_07_04Rule025SinOverSqrtSinClosedForm` with a change: ln(u) becomes ln|u|. Without it: the printed result contains
ln(cos(a + b x) + sin(a + b x) + √sin(c + d x)), which has no value over ℝ where that sum is
negative, although the integrand has one. -/
def rubi04_07_04Rule025SinOverSqrtSinClosedFormCorrected : CalculusRule := {rubi04_07_04Rule025SinOverSqrtSinClosedForm with
  id := rubi04_07_04Rule025SinOverSqrtSinClosedForm.id ++ "Corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .arcsin (.app2 .add (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app1 .abs (.app2 .add (.app2 .add (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .root (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))))) (.pow (.var "d") (.int (-1)))))}

theorem rubi04_07_04Rule025SinOverSqrtSinClosedFormCorrected_holds_real : rubi04_07_04Rule025SinOverSqrtSinClosedFormCorrected.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_07_04Rule025SinOverSqrtSinClosedFormCorrected.conditions rubi04_07_04Rule025SinOverSqrtSinClosedFormCorrected.body rubi04_07_04Rule025SinOverSqrtSinClosedFormCorrected.result
  intro env hcs t hF
  have hcs' : env "b" * env "c" + -(env "a" * env "d") = 0 ∧ env "d" * (env "b")⁻¹ = 2 ∧
      env "b" ≠ 0 := by
    simp [rubi04_07_04Rule025SinOverSqrtSinClosedForm, rubi04_07_04Rule025SinOverSqrtSinClosedFormCorrected, ConditionHoldsWithPowers, rubi04_07_04Rule025SinOverSqrtSinClosedFormCorrected, rubi04_07_04Rule025SinOverSqrtSinClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] at hcs
    tauto
  obtain ⟨h1, h2, hb⟩ := hcs'
  generalize ea : env "a" = a at *
  generalize eb : env "b" = b at *
  have hd : env "d" = 2 * b := by field_simp at h2; linarith
  have hc : env "c" = 2 * a := mul_left_cancel₀ hb (by rw [hd] at h1; linear_combination h1)
  have hs : ∀ᶠ v in 𝓝 t, 0 < Real.sin (2 * (a + b * v)) := hF.mono fun v hv => by
    have e : 2 * (a + b * v) = 2 * a + 2 * b * v := by ring
    simp [rubi04_07_04Rule025SinOverSqrtSinClosedFormCorrected, rubi04_07_04Rule025SinOverSqrtSinClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, hc, hd] at hv
    rw [e]
    exact lt_of_le_of_ne hv.1 fun h => hv.2 (by rw [← h, Real.sqrt_zero])
  have eG : ∀ v, evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) rubi04_07_04Rule025SinOverSqrtSinClosedFormCorrected.result =
      -Real.arcsin (Real.cos (a + b * v) - Real.sin (a + b * v)) * (2 * b)⁻¹ -
        Real.log (Real.cos (a + b * v) + Real.sin (a + b * v) + √(Real.sin (2 * (a + b * v)))) *
          (2 * b)⁻¹ := fun v => by
    have e : 2 * (a + b * v) = 2 * a + 2 * b * v := by ring
    rw [e]
    simp [rubi04_07_04Rule025SinOverSqrtSinClosedFormCorrected, rubi04_07_04Rule025SinOverSqrtSinClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, hc, hd, ea, eb, sub_eq_add_neg]
  have eF : evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" t) rubi04_07_04Rule025SinOverSqrtSinClosedFormCorrected.body =
      Real.sin (a + b * t) * (√(Real.sin (2 * (a + b * t))))⁻¹ := by
    have e : 2 * (a + b * t) = 2 * a + 2 * b * t := by ring
    rw [e]
    simp [rubi04_07_04Rule025SinOverSqrtSinClosedFormCorrected, rubi04_07_04Rule025SinOverSqrtSinClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, hc, hd, ea, eb]
  refine ⟨hs.mono fun v hv => ?_, ?_⟩
  · have h3 := (hasDerivAt_log_cos_add_sin_add_sqrt_sin_two_mul hv).1
    have h4 : -1 ≤ Real.cos (a + b * v) - Real.sin (a + b * v) ∧
        Real.cos (a + b * v) - Real.sin (a + b * v) ≤ 1 := by
      refine abs_le.1 (abs_le_one_iff_mul_self_le_one.2 ?_)
      rw [Real.sin_two_mul] at hv
      nlinarith [Real.sin_sq_add_cos_sq (a + b * v)]
    have e : 2 * (a + b * v) = 2 * a + 2 * b * v := by ring
    rw [e] at h3 hv
    simp [rubi04_07_04Rule025SinOverSqrtSinClosedFormCorrected, rubi04_07_04Rule025SinOverSqrtSinClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, hc, hd, ea, eb, sub_eq_add_neg] at h3 h4 ⊢
    exact ⟨⟨h4, hb⟩, ⟨hv.le, h3⟩, hb⟩
  · have dp : HasDerivAt (fun v => a + b * v) b t := by
      simpa using ((hasDerivAt_id' t).const_mul b).const_add a
    have ht := hs.self_of_nhds
    simp only [eG]
    rw [eF]
    refine ((((hasDerivAt_arcsin_cos_sub_sin ht).comp t dp).neg.mul_const (2 * b)⁻¹).sub
      (((hasDerivAt_log_cos_add_sin_add_sqrt_sin_two_mul ht).2.comp t dp).mul_const (2 * b)⁻¹)).congr_deriv ?_
    field_simp
    ring

end OSR.Rubi
