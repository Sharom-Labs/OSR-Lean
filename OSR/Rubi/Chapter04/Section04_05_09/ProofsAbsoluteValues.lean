module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.StatedAbsoluteValues
import OSR.IntegrationFindings
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteSquares
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Rubi section 4.5.9: forms for ℝ with an absolute value -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings Filter Topology

theorem rubi04_05_09Rule003PowerOfTrinomialInSecRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule003PowerOfTrinomialInSecRewritingCorrected.heads rubi04_05_09Rule003PowerOfTrinomialInSecRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule003PowerOfTrinomialInSecRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_05_09Rule003PowerOfTrinomialInSecRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .sec (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.powDefined_two_mul hy
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .sec (d + e * x)) n + c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .sec (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .sec (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_05_09Rule004PowerOfTrinomialInCscRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule004PowerOfTrinomialInCscRewritingCorrected.heads rubi04_05_09Rule004PowerOfTrinomialInCscRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule004PowerOfTrinomialInCscRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_05_09Rule004PowerOfTrinomialInCscRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .csc (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.powDefined_two_mul hy
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .csc (d + e * x)) n + c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .csc (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .csc (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingCorrected.heads rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .sec (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.powDefined_two_mul hy
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .sec (d + e * x)) n + c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .sec (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .sec (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingCorrected.heads rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_05_09Rule014CscPowerTimesPowerOfTrinomialInCscRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .csc (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.powDefined_two_mul hy
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .csc (d + e * x)) n + c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .csc (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .csc (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingCorrected.heads rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_05_09Rule023LinearInSecTimesPowerOfQuadraticInSecRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "A" = A, env "B" = B, env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ n, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (FieldInterpretation.real.withHeadInterpretation E).fn .sec (d + e * x) + c * (FieldInterpretation.real.withHeadInterpretation E).fn .sec (d + e * x) ^ 2) n := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (FieldInterpretation.real.withHeadInterpretation E).fn .sec (d + e * x)) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingCorrected.heads rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingCorrected.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_05_09Rule024LinearInCscTimesPowerOfQuadraticInCscRewritingCorrected] at hc ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true]
  generalize env "A" = A, env "B" = B, env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ n, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * (FieldInterpretation.real.withHeadInterpretation E).fn .csc (d + e * x) + c * (FieldInterpretation.real.withHeadInterpretation E).fn .csc (d + e * x) ^ 2) n := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := pow_eq_mul_abs_pow_of_mul_eq_sq E (S := b + 2 * c * (FieldInterpretation.real.withHeadInterpretation E).fn .csc (d + e * x)) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

end OSR.Rubi
