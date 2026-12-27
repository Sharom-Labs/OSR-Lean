module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules013To024OfArctanhOrArccothOfQuotientOfXBySqrtQuadraticBinomial
import OSR.Toolkit.LogarithmDerivatives
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! Variants of rules in section 7.3.7 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm` with a change: ln(u) becomes ln|u|. Without it: the printed result contains
ln(arctanh(c x/√(a + b x²))), which has no value over ℝ where x/c is negative, although the
integrand has one. -/
def rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected : CalculusRule := {rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm with
  id := rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm.id ++ "Corrected"
  offCutComplex := []
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app1 .ln (.app1 .abs
    (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add
      (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))))}

theorem rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected_holds_real : rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected.conditions rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected.body rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected.result
  intro env hcs t hF
  have hb : env "b" = env "c" ^ 2 := by
    have := hcs _ (List.mem_of_getElem? (i := 0) rfl)
    simpa [ConditionHoldsWithPowers, rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected, rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] using this
  have hc : env "c" ≠ 0 := by
    rintro h
    simp [ConditionHoldsWithPowers, rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected, rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, h] at hcs
  have hN : ∀ᶠ v in 𝓝 t, 0 < env "a" + env "b" * v ^ 2 ∧
      Real.artanh (env "c" * v * (√(env "a" + env "b" * v ^ 2))⁻¹) ≠ 0 ∧
      -1 < env "c" * v * (√(env "a" + env "b" * v ^ 2))⁻¹ ∧
        env "c" * v * (√(env "a" + env "b" * v ^ 2))⁻¹ < 1 := hF.mono fun v hv => by
    simp [rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected, rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] at hv ⊢
    have h1 : ¬√(env "a" + env "b" * v ^ 2) = 0 := by tauto
    have h2 := pos_of_real_sqrt_ne_zero h1
    tauto
  generalize ea : env "a" = a at *
  generalize eb : env "b" = b at *
  generalize ec : env "c" = c at *
  have ht := hN.self_of_nhds
  have dA := hasDerivAt_artanh_mul_div_sqrt_quadratic hb ht.1 ht.2.2.1 ht.2.2.2
  refine ⟨hN.mono fun v hv => ?_, ?_⟩
  · have h1 := (Real.sqrt_pos.2 hv.1).ne'
    simp [rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected, rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ea, eb, ec] at hv ⊢
    have := hv.1.le
    tauto
  · have h2 := (dA.log ht.2.1).const_mul c⁻¹
    simp [rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected, rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ea, eb, ec] at h2 ⊢
    refine h2.congr_deriv ?_
    field_simp

end OSR.Rubi
