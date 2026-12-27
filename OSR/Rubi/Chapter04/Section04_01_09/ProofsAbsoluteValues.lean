module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedAbsoluteValues
import OSR.IntegrationFindings
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteSquares
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Rubi section 4.1.9: forms for ℝ with an absolute value -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings Filter Topology

theorem rubi04_01_09Rule003PowerOfTrinomialInSinRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule003PowerOfTrinomialInSinRewritingCorrected.heads rubi04_01_09Rule003PowerOfTrinomialInSinRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule003PowerOfTrinomialInSinRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_09Rule003PowerOfTrinomialInSinRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.powDefined_two_mul hy
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n + c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_01_09Rule004PowerOfTrinomialInCosRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule004PowerOfTrinomialInCosRewritingCorrected.heads rubi04_01_09Rule004PowerOfTrinomialInCosRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule004PowerOfTrinomialInCosRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_09Rule004PowerOfTrinomialInCosRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.powDefined_two_mul hy
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n + c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewritingCorrected.heads rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_09Rule009SinPowerTimesPowerOfTrinomialInSinRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.powDefined_two_mul hy
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n + c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewritingCorrected.heads rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_09Rule010CosPowerTimesPowerOfTrinomialInCosRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.powDefined_two_mul hy
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n + c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingCorrected.heads rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_09Rule019CosPowerTimesPowerOfTrinomialInSinRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.powDefined_two_mul hy
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n + c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingCorrected.heads rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.powDefined_two_mul hy
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n + c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingCorrected.heads rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_09Rule029TanPowerTimesPowerOfTrinomialInSinRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.powDefined_two_mul hy
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n + c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingCorrected.heads rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_09Rule030CotPowerTimesPowerOfTrinomialInCosRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.powDefined_two_mul hy
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n + c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingCorrected.heads rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_09Rule039CotPowerTimesPowerOfTrinomialInSinRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.powDefined_two_mul hy
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n + c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingCorrected.heads rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_09Rule040TanPowerTimesPowerOfTrinomialInCosRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.powDefined_two_mul hy
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n + c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingCorrected.heads rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "A" = A, env "B" = B, env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ n, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x) + c * (FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x) ^ 2) n := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (FieldInterpretation.real.withHeadInterpretation E).sin (d + e * x)) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingCorrected.heads rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "A" = A, env "B" = B, env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ n, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x) + c * (FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x) ^ 2) n := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (FieldInterpretation.real.withHeadInterpretation E).cos (d + e * x)) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

end OSR.Rubi
