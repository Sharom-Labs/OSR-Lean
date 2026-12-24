module

public import OSR.Rubi.C4.S4_1_9.StatedAbsoluteValues
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.AbsoluteSquares
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.9: forms for ℝ with an absolute value -/

namespace OSR.Rubi.S4_1_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings Filter Topology

theorem rule3_corrected_v2fractional_real : CRule.HoldsFX rule3_corrected.heads rule3_corrected .real := by
  refine ⟨by simp [Supported, rule3_corrected.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule3_corrected] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExt.realWith E).powDefined ((Interp.real.withExt E).sin (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.dom_two_mul hy
  have hQ : (PowerExt.realWith E).powDefined (a + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) n + c * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := abs_square_power E (S := b + 2 * c * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rule4_corrected_v2fractional_real : CRule.HoldsFX rule4_corrected.heads rule4_corrected .real := by
  refine ⟨by simp [Supported, rule4_corrected.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule4_corrected] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExt.realWith E).powDefined ((Interp.real.withExt E).cos (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.dom_two_mul hy
  have hQ : (PowerExt.realWith E).powDefined (a + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) n + c * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := abs_square_power E (S := b + 2 * c * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rule9_corrected_v2fractional_real : CRule.HoldsFX rule9_corrected.heads rule9_corrected .real := by
  refine ⟨by simp [Supported, rule9_corrected.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule9_corrected] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExt.realWith E).powDefined ((Interp.real.withExt E).sin (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.dom_two_mul hy
  have hQ : (PowerExt.realWith E).powDefined (a + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) n + c * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := abs_square_power E (S := b + 2 * c * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rule10_corrected_v2fractional_real : CRule.HoldsFX rule10_corrected.heads rule10_corrected .real := by
  refine ⟨by simp [Supported, rule10_corrected.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule10_corrected] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExt.realWith E).powDefined ((Interp.real.withExt E).cos (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.dom_two_mul hy
  have hQ : (PowerExt.realWith E).powDefined (a + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) n + c * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := abs_square_power E (S := b + 2 * c * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rule19_corrected_v2fractional_real : CRule.HoldsFX rule19_corrected.heads rule19_corrected .real := by
  refine ⟨by simp [Supported, rule19_corrected.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule19_corrected] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExt.realWith E).powDefined ((Interp.real.withExt E).sin (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.dom_two_mul hy
  have hQ : (PowerExt.realWith E).powDefined (a + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) n + c * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := abs_square_power E (S := b + 2 * c * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rule20_corrected_v2fractional_real : CRule.HoldsFX rule20_corrected.heads rule20_corrected .real := by
  refine ⟨by simp [Supported, rule20_corrected.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule20_corrected] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExt.realWith E).powDefined ((Interp.real.withExt E).cos (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.dom_two_mul hy
  have hQ : (PowerExt.realWith E).powDefined (a + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) n + c * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := abs_square_power E (S := b + 2 * c * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rule29_corrected_v2fractional_real : CRule.HoldsFX rule29_corrected.heads rule29_corrected .real := by
  refine ⟨by simp [Supported, rule29_corrected.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule29_corrected] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExt.realWith E).powDefined ((Interp.real.withExt E).sin (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.dom_two_mul hy
  have hQ : (PowerExt.realWith E).powDefined (a + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) n + c * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := abs_square_power E (S := b + 2 * c * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rule30_corrected_v2fractional_real : CRule.HoldsFX rule30_corrected.heads rule30_corrected .real := by
  refine ⟨by simp [Supported, rule30_corrected.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule30_corrected] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExt.realWith E).powDefined ((Interp.real.withExt E).cos (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.dom_two_mul hy
  have hQ : (PowerExt.realWith E).powDefined (a + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) n + c * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := abs_square_power E (S := b + 2 * c * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rule39_corrected_v2fractional_real : CRule.HoldsFX rule39_corrected.heads rule39_corrected .real := by
  refine ⟨by simp [Supported, rule39_corrected.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule39_corrected] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExt.realWith E).powDefined ((Interp.real.withExt E).sin (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.dom_two_mul hy
  have hQ : (PowerExt.realWith E).powDefined (a + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) n + c * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := abs_square_power E (S := b + 2 * c * (PowerExt.realWith E).pow ((Interp.real.withExt E).sin (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rule40_corrected_v2fractional_real : CRule.HoldsFX rule40_corrected.heads rule40_corrected .real := by
  refine ⟨by simp [Supported, rule40_corrected.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule40_corrected] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true]
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hy : (PowerExt.realWith E).powDefined ((Interp.real.withExt E).cos (d + e * x)) n := by assumption
  have hy2 := L.pow_two_mul hy
  have hy3 := L.dom_two_mul hy
  have hQ : (PowerExt.realWith E).powDefined (a + b * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) n + c * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) (2 * n)) p := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := abs_square_power E (S := b + 2 * c * (PowerExt.realWith E).pow ((Interp.real.withExt E).cos (d + e * x)) n) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by rw [hy2]; linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rule47_corrected_v2fractional_real : CRule.HoldsFX rule47_corrected.heads rule47_corrected .real := by
  refine ⟨by simp [Supported, rule47_corrected.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule47_corrected] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true]
  generalize env "A" = A, env "B" = B, env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ n, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ : (PowerExt.realWith E).powDefined (a + b * (Interp.real.withExt E).sin (d + e * x) + c * (Interp.real.withExt E).sin (d + e * x) ^ 2) n := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := abs_square_power E (S := b + 2 * c * (Interp.real.withExt E).sin (d + e * x)) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

theorem rule48_corrected_v2fractional_real : CRule.HoldsFX rule48_corrected.heads rule48_corrected .real := by
  refine ⟨by simp [Supported, rule48_corrected.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t _ => ?_
  simp only [Doms, and_true]
  slope_values [rule48_corrected] at hc ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true]
  generalize env "A" = A, env "B" = B, env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨h4, c0⟩ := hc
  refine ⟨(4 * c)⁻¹ ^ n, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ : (PowerExt.realWith E).powDefined (a + b * (Interp.real.withExt E).cos (d + e * x) + c * (Interp.real.withExt E).cos (d + e * x) ^ 2) n := by assumption
  obtain ⟨d1, d2, d3, d4⟩ := abs_square_power E (S := b + 2 * c * (Interp.real.withExt E).cos (d + e * x)) (k := 4 * c) (mul_ne_zero four_ne_zero c0) (by linear_combination -h4) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · grind
  · grind
  · exact d3
  · rw [← d4]
    first | done | ring

end OSR.Rubi.S4_1_9
