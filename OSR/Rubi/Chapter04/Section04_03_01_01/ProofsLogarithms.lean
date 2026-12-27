module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_01.StatedLogarithms
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # Rubi section 4.3.1.1: logarithms, for ℝ and off the branch cut for ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_01_01Rule003TanClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_01Rule003TanClosedFormAbsoluteValueForm.heads rubi04_03_01_01Rule003TanClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_01Rule003TanClosedFormAbsoluteValueForm.heads], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi04_03_01_01Rule003TanClosedFormAbsoluteValueForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two, withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hcs hF ⊢
  generalize env "c" = c, env "d" = d at *
  have hp : HasDerivAt (fun v => c + d * v) d t :=
    (((hasDerivAt_id' t).const_mul d).const_add c).congr_deriv (mul_one d)
  obtain ⟨⟨hkd, hk⟩, hd⟩ := hcs
  have hu : HasDerivAt (fun v => ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [c, d]) * Real.cos (c + d * v)) (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [c, d]) * (-Real.sin (c + d * t) * d)) t :=
    ((Real.hasDerivAt_cos _).comp t hp).const_mul _
  have h0 : ∀ᶠ v in 𝓝 t, ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [c, d]) * Real.cos (c + d * v) ≠ 0 := hF.mono fun v hv => mul_ne_zero hk hv
  have h1 := h0.self_of_nhds
  have hl := hu.log h0.self_of_nhds
  have hL : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).lnDefined (|((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [c, d])| * |Real.cos (c + d * v)|) := h0.mono fun v hv => by rw [← abs_mul]; exact abs_pos.2 hv
  refine ⟨⟨⟨hkd, hL⟩, .inl hd⟩, ?_⟩
  refine ((hl.const_mul (-d⁻¹)).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change -(Real.log (|((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [c, d])| * |Real.cos (c + d * v)|) * d⁻¹) = -d⁻¹ * Real.log (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [c, d]) * Real.cos (c + d * v))
    rw [← abs_mul, Real.log_abs]
    ring
  · change _ = Real.tan (c + d * t)
    have h2 := (mul_ne_zero_iff.1 h1).2
    rw [Real.tan_eq_sin_div_cos]
    field_simp

theorem rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts.conditions rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts.body rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  have hd := ne_zero_of_conditionHoldsWithPowers hcs "d" (by simp [rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts])
  have hk := hcs _ (List.mem_of_getElem? (i := 0) rfl)
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers] at hk
  exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, hk.1],
    ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := env "c") hd).const_mul hk.2).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers]⟩

theorem rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts.heads rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts.body rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts.offCutComplex)
    rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have fc := TrigAndExpLaws.complexWithHeads E
  simp [rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "c" = c, env "d" = d at *
  replace hC := hC.2
  have hp : HasDerivAt (fun v => c + d * v) d t :=
    (((hasDerivAt_id' t).const_mul d).const_add c).congr_deriv (mul_one d)
  obtain ⟨⟨hkd, hk⟩, hd⟩ := hcs
  have hu : HasDerivAt (fun v => ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [c, d]) * Complex.cos (c + d * v)) (((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [c, d]) * (-Complex.sin (c + d * t) * d)) t :=
    ((Complex.hasDerivAt_cos _).comp t hp).const_mul _
  have h0 : ∀ᶠ v in 𝓝 t, ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [c, d]) * Complex.cos (c + d * v) ≠ 0 := hF.mono fun v hv => mul_ne_zero hk hv
  have h1 := h0.self_of_nhds
  have hl := hu.clog hC.self_of_nhds
  have hL : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [c, d]) * Complex.cos (c + d * v)) := hC.mono fun v hv => Complex.slitPlane_ne_zero hv
  refine ⟨⟨⟨hkd, hL⟩, .inl hd⟩, ?_⟩
  refine ((hl.const_mul (-d⁻¹)).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change -(Complex.log (((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [c, d]) * Complex.cos (c + d * v)) * d⁻¹) = -d⁻¹ * Complex.log (((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [c, d]) * Complex.cos (c + d * v))
    ring
  · change _ = Complex.tan (c + d * t)
    have h2 := (mul_ne_zero_iff.1 h1).2
    rw [Complex.tan_eq_sin_div_cos]
    field_simp

end OSR.Rubi
