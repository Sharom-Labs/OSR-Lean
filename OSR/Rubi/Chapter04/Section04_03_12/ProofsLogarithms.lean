module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_12.StatedLogarithms
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # Rubi section 4.3.12: logarithms, for ℝ and off the branch cut for ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAbsoluteValueForm.heads rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAbsoluteValueForm.heads], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAbsoluteValueForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two, withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hp : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * t)) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have hu : HasDerivAt (fun v => Real.cos (a + b * v + c * v ^ 2)) (-Real.sin (a + b * t + c * t ^ 2) * (b + c * (2 * t))) t :=
    (Real.hasDerivAt_cos _).comp t hp
  have h0 : ∀ᶠ v in 𝓝 t, Real.cos (a + b * v + c * v ^ 2) ≠ 0 := hF
  have h1 := h0.self_of_nhds
  have hl := hu.log h0.self_of_nhds
  obtain ⟨hr, hc⟩ := hcs
  refine ⟨⟨h0.mono fun v hv => abs_pos.2 hv, .inl hc⟩, ?_⟩
  refine ((hl.const_mul (-(e * (c⁻¹ * 2⁻¹)))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change -(e * Real.log |Real.cos (a + b * v + c * v ^ 2)| * (c⁻¹ * 2⁻¹)) = _
    rw [Real.log_abs]
    ring
  · change _ = (d + e * t) * Real.tan (a + b * t + c * t ^ 2)
    rw [Real.tan_eq_sin_div_cos]
    generalize Real.sin (a + b * t + c * t ^ 2) = S at *
    generalize Real.cos (a + b * t + c * t ^ 2) = C at *
    field_simp
    linear_combination (-1 : ℝ) * S * hr

theorem rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts.conditions rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts.body rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : env "c" ≠ 0 := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts])
  exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], (hasNonzeroDerivativeNear_sin_quadratic (t := t) (a := env "a" + Real.pi / 2) (b := env "b") hc).congr fun v => by
    rw [show env "a" + Real.pi / 2 + env "b" * v + env "c" * v ^ 2 = env "a" + env "b" * v + env "c" * v ^ 2 + Real.pi / 2 by ring, Complex.sin_add_pi_div_two]
    simp [evalWithPowers, K.pow_two]
    rfl⟩

theorem rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts.heads rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts.body rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts.offCutComplex)
    rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have fc := TrigAndExpLaws.complexWithHeads E
  simp [rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hp : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * t)) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have hu : HasDerivAt (fun v => Complex.cos (a + b * v + c * v ^ 2)) (-Complex.sin (a + b * t + c * t ^ 2) * (b + c * (2 * t))) t :=
    (Complex.hasDerivAt_cos _).comp t hp
  have h0 : ∀ᶠ v in 𝓝 t, Complex.cos (a + b * v + c * v ^ 2) ≠ 0 := hF
  have h1 := h0.self_of_nhds
  have hl := hu.clog hC.self_of_nhds
  obtain ⟨hr, hc⟩ := hcs
  refine ⟨⟨hC.mono fun v hv => Complex.slitPlane_ne_zero hv, .inl hc⟩, ?_⟩
  refine ((hl.const_mul (-(e * (c⁻¹ * 2⁻¹)))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change -(e * Complex.log (Complex.cos (a + b * v + c * v ^ 2)) * (c⁻¹ * 2⁻¹)) = _
    ring
  · change _ = (d + e * t) * Complex.tan (a + b * t + c * t ^ 2)
    rw [Complex.tan_eq_sin_div_cos]
    generalize Complex.sin (a + b * t + c * t ^ 2) = S at *
    generalize Complex.cos (a + b * t + c * t ^ 2) = C at *
    field_simp
    linear_combination (-1 : ℂ) * S * hr

theorem rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAbsoluteValueForm.heads rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAbsoluteValueForm.heads], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAbsoluteValueForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two, withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hp : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * t)) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have hu : HasDerivAt (fun v => Real.sin (a + b * v + c * v ^ 2)) (Real.cos (a + b * t + c * t ^ 2) * (b + c * (2 * t))) t :=
    (Real.hasDerivAt_sin _).comp t hp
  have h0 : ∀ᶠ v in 𝓝 t, Real.sin (a + b * v + c * v ^ 2) ≠ 0 := hF
  have h1 := h0.self_of_nhds
  have hl := hu.log h0.self_of_nhds
  obtain ⟨hr, hc⟩ := hcs
  refine ⟨⟨h0.mono fun v hv => abs_pos.2 hv, .inl hc⟩, ?_⟩
  refine ((hl.const_mul ((e * (c⁻¹ * 2⁻¹)))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change e * Real.log |Real.sin (a + b * v + c * v ^ 2)| * (c⁻¹ * 2⁻¹) = _
    rw [Real.log_abs]
    ring
  · change _ = (d + e * t) * Real.cot (a + b * t + c * t ^ 2)
    rw [Real.cot_eq_cos_div_sin]
    generalize Real.sin (a + b * t + c * t ^ 2) = S at *
    generalize Real.cos (a + b * t + c * t ^ 2) = C at *
    field_simp
    linear_combination (-1 : ℝ) * C * hr

theorem rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts.conditions rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts.body rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : env "c" ≠ 0 := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts])
  exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], (hasNonzeroDerivativeNear_sin_quadratic (t := t) (a := env "a") (b := env "b") hc).congr fun v => by
    simp [evalWithPowers, K.pow_two]
    rfl⟩

theorem rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts.heads rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts.body rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts.offCutComplex)
    rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have fc := TrigAndExpLaws.complexWithHeads E
  simp [rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hp : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * t)) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have hu : HasDerivAt (fun v => Complex.sin (a + b * v + c * v ^ 2)) (Complex.cos (a + b * t + c * t ^ 2) * (b + c * (2 * t))) t :=
    (Complex.hasDerivAt_sin _).comp t hp
  have h0 : ∀ᶠ v in 𝓝 t, Complex.sin (a + b * v + c * v ^ 2) ≠ 0 := hF
  have h1 := h0.self_of_nhds
  have hl := hu.clog hC.self_of_nhds
  obtain ⟨hr, hc⟩ := hcs
  refine ⟨⟨hC.mono fun v hv => Complex.slitPlane_ne_zero hv, .inl hc⟩, ?_⟩
  refine ((hl.const_mul ((e * (c⁻¹ * 2⁻¹)))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change e * Complex.log (Complex.sin (a + b * v + c * v ^ 2)) * (c⁻¹ * 2⁻¹) = _
    ring
  · change _ = (d + e * t) * Complex.cot (a + b * t + c * t ^ 2)
    rw [Complex.cot_eq_cos_div_sin]
    generalize Complex.sin (a + b * t + c * t ^ 2) = S at *
    generalize Complex.cos (a + b * t + c * t ^ 2) = C at *
    field_simp
    linear_combination (-1 : ℂ) * C * hr

end OSR.Rubi
