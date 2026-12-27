module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedLogarithms
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocallyConstantSums
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # Rubi section 4.3.2.1: logarithms, for ℝ and off the branch cut for ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAbsoluteValueForm.heads rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAbsoluteValueForm.heads], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAbsoluteValueForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two, withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  have hp : HasDerivAt (fun v => e + f * v) f t :=
    (((hasDerivAt_id' t).const_mul f).const_add e).congr_deriv (mul_one f)
  obtain ⟨hr, ⟨hkd, hk⟩, hb, hf⟩ := hcs
  obtain ⟨hF1, hF2⟩ := hF
  have hu : HasDerivAt (fun v => ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [a, e, f, b]) * (a * Real.cos (e + f * v) + b * Real.sin (e + f * v)))
      (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [a, e, f, b]) * (a * (-Real.sin (e + f * t) * f) + b * (Real.cos (e + f * t) * f))) t :=
    (((((Real.hasDerivAt_cos _).comp t hp).const_mul a)).add
      (((Real.hasDerivAt_sin _).comp t hp).const_mul b)).const_mul _
  have hw : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 ∧ a + b * Real.tan (e + f * v) ≠ 0 :=
    (hF1.and hF2).mono fun v hv => ⟨hv.1, K.ne_zero_of_ne_zero_or_powDefined_neg_one hv.2⟩
  have h0 : ∀ᶠ v in 𝓝 t, ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [a, e, f, b]) * (a * Real.cos (e + f * v) + b * Real.sin (e + f * v)) ≠ 0 := hw.mono fun v hv => mul_ne_zero hk (by
    have h3 := mul_ne_zero hv.1 hv.2
    rwa [Real.tan_eq_sin_div_cos, show Real.cos (e + f * v) * (a + b * (Real.sin (e + f * v) / Real.cos (e + f * v))) =
      a * Real.cos (e + f * v) + b * Real.sin (e + f * v) from by have := hv.1; field_simp] at h3)
  have h1 := h0.self_of_nhds
  have hl := hu.log h0.self_of_nhds
  have hL : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).lnDefined (|((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [a, e, f, b])| * |a * Real.cos (e + f * v) + b * Real.sin (e + f * v)|) := h0.mono fun v hv => by rw [← abs_mul]; exact abs_pos.2 hv
  refine ⟨⟨.inl ⟨hb, hf⟩, hkd, hL⟩, ?_⟩
  refine ((hl.const_mul (c * (f⁻¹ * b⁻¹))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change c * (f⁻¹ * b⁻¹) * Real.log (|((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [a, e, f, b])| * |a * Real.cos (e + f * v) + b * Real.sin (e + f * v)|) = c * (f⁻¹ * b⁻¹) * Real.log (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [a, e, f, b]) * (a * Real.cos (e + f * v) + b * Real.sin (e + f * v)))
    rw [← abs_mul, Real.log_abs]
  · change _ = (c + d * Real.tan (e + f * t)) * (a + b * Real.tan (e + f * t))⁻¹
    have h2 := (mul_ne_zero_iff.1 h1).2
    have h3 := hw.self_of_nhds.1
    have h4 := hw.self_of_nhds.2
    rw [Real.tan_eq_sin_div_cos] at h4 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [a, e, f, b] = k at *
    generalize Real.sin (e + f * t) = S at *
    generalize Real.cos (e + f * t) = C at *
    have h5 : a * C + b * S ≠ 0 := h2
    rw [show a + b * (S / C) = (a * C + b * S) / C from by field_simp]
    field_simp
    linear_combination (-1 : ℝ) * S * hr

theorem rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts.conditions rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts.body rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts])
  have hf := ne_zero_of_conditionHoldsWithPowers hcs "f" (by simp [rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts])
  have hk := hcs _ (List.mem_of_getElem? (i := 1) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers] at hk
  exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hk.1],
    ((hasNonzeroDerivativeNear_cosine_add_sine (E := E) (t := t) (a := env "a") (b := 0) (d := env "e") (.inr hb) hf).const_mul
      hk.2).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩

theorem rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts.heads rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts.body rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts.offCutComplex)
    rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have fc := TrigAndExpLaws.complexWithHeads E
  simp [rubi04_03_02_01Rule009LinearInTanOverLinearInTanClosedFormAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  replace hC := hC.2
  have hp : HasDerivAt (fun v => e + f * v) f t :=
    (((hasDerivAt_id' t).const_mul f).const_add e).congr_deriv (mul_one f)
  obtain ⟨hr, ⟨hkd, hk⟩, hb, hf⟩ := hcs
  obtain ⟨hF1, hF2⟩ := hF
  have hu : HasDerivAt (fun v => ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, e, f, b]) * (a * Complex.cos (e + f * v) + b * Complex.sin (e + f * v)))
      (((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, e, f, b]) * (a * (-Complex.sin (e + f * t) * f) + b * (Complex.cos (e + f * t) * f))) t :=
    (((((Complex.hasDerivAt_cos _).comp t hp).const_mul a)).add
      (((Complex.hasDerivAt_sin _).comp t hp).const_mul b)).const_mul _
  have hw : ∀ᶠ v in 𝓝 t, Complex.cos (e + f * v) ≠ 0 ∧ a + b * Complex.tan (e + f * v) ≠ 0 :=
    (hF1.and hF2).mono fun v hv => ⟨hv.1, K.ne_zero_of_ne_zero_or_powDefined_neg_one hv.2⟩
  have h0 : ∀ᶠ v in 𝓝 t, ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, e, f, b]) * (a * Complex.cos (e + f * v) + b * Complex.sin (e + f * v)) ≠ 0 := hw.mono fun v hv => mul_ne_zero hk (by
    have h3 := mul_ne_zero hv.1 hv.2
    rwa [Complex.tan_eq_sin_div_cos, show Complex.cos (e + f * v) * (a + b * (Complex.sin (e + f * v) / Complex.cos (e + f * v))) =
      a * Complex.cos (e + f * v) + b * Complex.sin (e + f * v) from by have := hv.1; field_simp] at h3)
  have h1 := h0.self_of_nhds
  have hl := hu.clog hC.self_of_nhds
  have hL : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, e, f, b]) * (a * Complex.cos (e + f * v) + b * Complex.sin (e + f * v))) := hC.mono fun v hv => Complex.slitPlane_ne_zero hv
  refine ⟨⟨.inl ⟨hb, hf⟩, hkd, hL⟩, ?_⟩
  refine ((hl.const_mul (c * (f⁻¹ * b⁻¹))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change c * (f⁻¹ * b⁻¹) * Complex.log (((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, e, f, b]) * (a * Complex.cos (e + f * v) + b * Complex.sin (e + f * v))) = c * (f⁻¹ * b⁻¹) * Complex.log (((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, e, f, b]) * (a * Complex.cos (e + f * v) + b * Complex.sin (e + f * v)))
    rfl
  · change _ = (c + d * Complex.tan (e + f * t)) * (a + b * Complex.tan (e + f * t))⁻¹
    have h2 := (mul_ne_zero_iff.1 h1).2
    have h3 := hw.self_of_nhds.1
    have h4 := hw.self_of_nhds.2
    rw [Complex.tan_eq_sin_div_cos] at h4 ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, e, f, b] = k at *
    generalize Complex.sin (e + f * t) = S at *
    generalize Complex.cos (e + f * t) = C at *
    have h5 : a * C + b * S ≠ 0 := h2
    rw [show a + b * (S / C) = (a * C + b * S) / C from by field_simp]
    field_simp
    linear_combination (-1 : ℂ) * S * hr

end OSR.Rubi
