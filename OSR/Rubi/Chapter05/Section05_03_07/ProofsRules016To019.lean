module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
import OSR.Toolkit.LogarithmDerivatives
import OSR.Toolkit.PowersOfSquares
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! Variants of rules in section 5.3.7 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction` with a change: ln(x) becomes ln|x|, in the result and in the integral that remains.
Without it: the printed result contains ln(x), which has no value over ℝ where x is negative,
although the integrand has one. -/
def rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCorrected : CalculusRule := {rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction with
  id := rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.id ++ "Corrected"
  offCutComplex := []
  result := (.app2 .add (.app2 .mul (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))) (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.var "c") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]}

theorem rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCorrected_holds_real : rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCorrected.HoldsForAllExponents .real := by
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCorrected.conditions rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCorrected.body rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCorrected.result
    rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCorrected.integrals
  intro env hcs t hF
  have hb : env "b" + env "c" ^ 2 = 0 := by
    have := hcs _ (List.mem_of_getElem? (i := 0) rfl)
    simpa [ConditionHoldsWithPowers, rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCorrected, rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] using this
  have hN : ∀ᶠ v in 𝓝 t, 0 < env "a" + env "b" * v ^ 2 ∧
      env "c" * v * (√(env "a" + env "b" * v ^ 2))⁻¹ ≠ 0 ∧ v ≠ 0 := hF.mono fun v hv => by
    simp [rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCorrected, rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] at hv ⊢
    have h1 : ¬√(env "a" + env "b" * v ^ 2) = 0 := by tauto
    have h2 := pos_of_real_sqrt_ne_zero h1
    tauto
  generalize ea : env "a" = a at *
  generalize eb : env "b" = b at *
  generalize ec : env "c" = c at *
  have ht := hN.self_of_nhds
  have dA := hasDerivAt_arctan_inv_mul_div_sqrt_quadratic hb ht.1 ht.2.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨hN.mono fun v hv => ?_, ?_⟩⟩
  · simp only [rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCorrected, List.mem_singleton] at hi
    subst hi
    refine hN.mono fun v hv => ?_
    have h1 := (Real.sqrt_pos.2 hv.1).ne'
    simp [rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCorrected, rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ea, eb]
    exact ⟨hv.2.2, hv.1.le, h1⟩
  · have h1 := (Real.sqrt_pos.2 hv.1).ne'
    have h2 := hv.2.1
    simp [rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCorrected, rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ea, eb, ec] at h2 ⊢
    have := hv.1.le
    have := hv.2.2
    tauto
  · have h1 := hΦ _ (List.mem_singleton.2 rfl)
    have h2 := (dA.mul (Real.hasDerivAt_log ht.2.2)).add (h1.const_mul c)
    simp [rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCorrected, rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ea, eb, ec] at h2 ⊢
    refine h2.congr_deriv ?_
    ring

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm` with a change: ln(u) becomes ln|u|. Without it: the printed result contains ln(arctan(c
x/√(a + b x²))), which has no value over ℝ where x/c is negative, although the integrand has one. -/
def rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected : CalculusRule := {rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm with
  id := rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm.id ++ "Corrected"
  offCutComplex := []
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app1 .ln (.app1 .abs
    (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add
      (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))))}

theorem rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected_holds_real : rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected.conditions rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected.body rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected.result
  intro env hcs t hF
  have hb : env "b" + env "c" ^ 2 = 0 := by
    have := hcs _ (List.mem_of_getElem? (i := 0) rfl)
    simpa [ConditionHoldsWithPowers, rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected, rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] using this
  have hc : env "c" ≠ 0 := by
    rintro h
    simp [ConditionHoldsWithPowers, rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected, rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, h] at hcs
  have hN : ∀ᶠ v in 𝓝 t, 0 < env "a" + env "b" * v ^ 2 ∧
      Real.arctan (env "c" * v * (√(env "a" + env "b" * v ^ 2))⁻¹) ≠ 0 := hF.mono fun v hv => by
    simp [rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected, rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] at hv ⊢
    have h1 : ¬√(env "a" + env "b" * v ^ 2) = 0 := by tauto
    have h2 := pos_of_real_sqrt_ne_zero h1
    tauto
  generalize ea : env "a" = a at *
  generalize eb : env "b" = b at *
  generalize ec : env "c" = c at *
  have ht := hN.self_of_nhds
  have dA := hasDerivAt_arctan_mul_div_sqrt_quadratic hb ht.1
  refine ⟨hN.mono fun v hv => ?_, ?_⟩
  · have h1 := (Real.sqrt_pos.2 hv.1).ne'
    simp [rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected, rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ea, eb, ec] at hv ⊢
    have := hv.1.le
    tauto
  · have h2 := (dA.log ht.2).const_mul c⁻¹
    simp [rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrected, rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ea, eb, ec] at h2 ⊢
    refine h2.congr_deriv ?_
    field_simp

end OSR.Rubi
