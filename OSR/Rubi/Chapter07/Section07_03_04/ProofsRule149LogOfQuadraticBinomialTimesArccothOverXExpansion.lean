module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules128To149WithLogarithmsAndGeneralForms
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.LogarithmDerivatives
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! Variants of rules in section 7.3.4 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01` with a change: ln(-c² x²) becomes ln|-c² x²|, in the
coefficient and in the integral that remains. Without it: the printed result contains ln(-c² x²),
which has no value over ℝ for any x. -/
def rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01Corrected : CalculusRule := {rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01 with
  id := rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01.id ++ "Corrected"
  offCutComplex := []
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))) (.var "I1")) (.var "I2")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I3"))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I4")))
  integrals := [("I1", (.app2 .mul (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))) (.pow (.var "x") (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))))) (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.pow (.var "x") (.int (-1))))), ("I3", (.app2 .mul (.pow (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2)) (.pow (.var "x") (.int (-1))))), ("I4", (.app2 .mul (.pow (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2)) (.pow (.var "x") (.int (-1)))))]}

theorem rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01Corrected_holds_real : rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01Corrected.HoldsForAllExponents .real := by
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01Corrected.conditions rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01Corrected.body rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01Corrected.result
    rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01Corrected.integrals
  intro env hcs t hF
  have hg : env "c" ^ 2 * env "f" + env "g" = 0 := by
    have := hcs _ (List.mem_of_getElem? (i := 0) rfl)
    simpa [ConditionHoldsWithPowers, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01Corrected, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] using this
  have hN : ∀ᶠ v in 𝓝 t, (0 < env "f" + env "g" * v ^ 2) ∧ env "c" * v ≠ 0 ∧
      -1 < (env "c" * v)⁻¹ ∧ (env "c" * v)⁻¹ < 1 := hF.mono fun v hv => by
    simp [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01Corrected, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] at hv ⊢
    tauto
  generalize ef : env "f" = f at *
  generalize eg : env "g" = g at *
  generalize ec : env "c" = c at *
  have ht := hN.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨hN.mono fun v hv => ?_, ?_⟩⟩
  · refine hN.mono fun v hv => ?_
    have h1 : 0 < 1 + -(c * v)⁻¹ := by linarith [hv.2.2.2]
    have h2 : 0 < 1 + (c * v)⁻¹ := by linarith [hv.2.2.1]
    have h5 : 0 < c ^ 2 * v ^ 2 := by
      rw [← mul_pow]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hv.2.1).symm
    have h3 := hv.2.1
    have h4 := hv.2.2
    simp only [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01Corrected, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01Corrected, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ec] at h1 h2 h3 h4 ⊢ <;> tauto
  · have h1 : 0 < 1 + -(c * v)⁻¹ := by linarith [hv.2.2.2]
    have h2 : 0 < 1 + (c * v)⁻¹ := by linarith [hv.2.2.1]
    have h5 : 0 < c ^ 2 * v ^ 2 := by
      rw [← mul_pow]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hv.2.1).symm
    have h3 := hv.2.1
    have h4 := hv.1
    simp [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01Corrected, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ec, ef, eg] at h1 h2 h3 h4 ⊢
    tauto
  · have j1 := hΦ _ (List.mem_of_getElem? (i := 0) rfl)
    have j2 := hΦ _ (List.mem_of_getElem? (i := 1) rfl)
    have j3 := hΦ _ (List.mem_of_getElem? (i := 2) rfl)
    have j4 := hΦ _ (List.mem_of_getElem? (i := 3) rfl)
    have h2 := (((j1.const_mul (Real.log (-f))).add j2).add (j3.const_mul (-1 / 2))).add
      (j4.const_mul (1 / 2))
    refine (h2.congr_of_eventuallyEq (hN.mono fun v hv => ?_)).congr_deriv ?_
    · have h3 := log_quadratic_sub_logs_eq_log_neg hg hv.2.1 hv.1 hv.2.2.1 hv.2.2.2
      simp [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01Corrected, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ec, ef, eg, sub_eq_add_neg] at h3 ⊢
      rw [h3]
      ring
    · have h3 := log_quadratic_sub_logs_eq_log_neg hg ht.2.1 ht.1 ht.2.2.1 ht.2.2.2
      have h4 := artanh_eq_half_log_difference _ ht.2.2.1 ht.2.2.2
      simp [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01Corrected, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ec, ef, eg, sub_eq_add_neg] at h3 h4 ⊢
      rw [← h3, h4]
      ring

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion` with a change: ln(-c² x²) becomes ln|-c² x²|, in the coefficient and in
the integral that remains. Without it: the printed result contains ln(-c² x²), which has no value
over ℝ for any x. -/
def rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCorrected : CalculusRule := {rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion with
  id := rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion.id ++ "Corrected"
  offCutComplex := []
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))) (.var "I1")) (.var "I2")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I3"))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I4")))
  integrals := [("I1", (.app2 .mul (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))) (.pow (.var "x") (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))))) (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.pow (.var "x") (.int (-1))))), ("I3", (.app2 .mul (.pow (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2)) (.pow (.var "x") (.int (-1))))), ("I4", (.app2 .mul (.pow (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2)) (.pow (.var "x") (.int (-1)))))]}

theorem rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCorrected_holds_real : rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCorrected.HoldsForAllExponents .real := by
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCorrected.conditions rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCorrected.body rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCorrected.result
    rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCorrected.integrals
  intro env hcs t hF
  have hg : env "c" ^ 2 * env "f" + env "g" = 0 := by
    have := hcs _ (List.mem_of_getElem? (i := 0) rfl)
    simpa [ConditionHoldsWithPowers, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCorrected, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] using this
  have hN : ∀ᶠ v in 𝓝 t, (0 < env "f" + env "g" * v ^ 2) ∧ env "c" * v ≠ 0 ∧
      -1 < (env "c" * v)⁻¹ ∧ (env "c" * v)⁻¹ < 1 := hF.mono fun v hv => by
    simp [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCorrected, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] at hv ⊢
    tauto
  generalize ef : env "f" = f at *
  generalize eg : env "g" = g at *
  generalize ec : env "c" = c at *
  have ht := hN.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨hN.mono fun v hv => ?_, ?_⟩⟩
  · refine hN.mono fun v hv => ?_
    have h1 : 0 < 1 + -(c * v)⁻¹ := by linarith [hv.2.2.2]
    have h2 : 0 < 1 + (c * v)⁻¹ := by linarith [hv.2.2.1]
    have h5 : 0 < c ^ 2 * v ^ 2 := by
      rw [← mul_pow]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hv.2.1).symm
    have h3 := hv.2.1
    have h4 := hv.2.2
    simp only [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCorrected, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCorrected, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ec] at h1 h2 h3 h4 ⊢ <;> tauto
  · have h1 : 0 < 1 + -(c * v)⁻¹ := by linarith [hv.2.2.2]
    have h2 : 0 < 1 + (c * v)⁻¹ := by linarith [hv.2.2.1]
    have h5 : 0 < c ^ 2 * v ^ 2 := by
      rw [← mul_pow]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hv.2.1).symm
    have h3 := hv.2.1
    have h4 := hv.1
    simp [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCorrected, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ec, ef, eg] at h1 h2 h3 h4 ⊢
    tauto
  · have j1 := hΦ _ (List.mem_of_getElem? (i := 0) rfl)
    have j2 := hΦ _ (List.mem_of_getElem? (i := 1) rfl)
    have j3 := hΦ _ (List.mem_of_getElem? (i := 2) rfl)
    have j4 := hΦ _ (List.mem_of_getElem? (i := 3) rfl)
    have h2 := (((j1.const_mul (Real.log (-f))).add j2).add (j3.const_mul (-1 / 2))).add
      (j4.const_mul (1 / 2))
    refine (h2.congr_of_eventuallyEq (hN.mono fun v hv => ?_)).congr_deriv ?_
    · have h3 := log_quadratic_sub_logs_eq_log_neg hg hv.2.1 hv.1 hv.2.2.1 hv.2.2.2
      simp [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCorrected, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ec, ef, eg, sub_eq_add_neg] at h3 ⊢
      rw [h3]
      ring
    · have h3 := log_quadratic_sub_logs_eq_log_neg hg ht.2.1 ht.1 ht.2.2.1 ht.2.2.2
      have h4 := artanh_eq_half_log_difference _ ht.2.2.1 ht.2.2.2
      simp [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCorrected, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs, ec, ef, eg, sub_eq_add_neg] at h3 h4 ⊢
      rw [← h3, h4]
      ring

end OSR.Rubi
