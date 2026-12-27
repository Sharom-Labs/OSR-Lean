module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedCubeRoots
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Section 1.1.2.3: substitutions with a cube or fourth root, with absolute values -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit OSR.Rubi.Stated.Common

theorem rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionCorrected_holds_real_with_heads_aux (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionCorrected.conditions
      (undefinedAtZerosOf rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionCorrected.body rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionCorrected.excluded) rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionCorrected.result rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionCorrected.integrals
      rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionCorrected.substs := by
  refine (InterpretationLaws.realWithHeads E).substitution_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionCorrected, rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitution, undefinedAtZerosOf] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := hF.mono fun v hv =>
    real_base_pos 1 4 (by decide) (by norm_num) (InterpretationLaws.of_int_or_of_not_dvd 1 4 (by decide) (by norm_num) hv.1.1)
  obtain ⟨ha, hb⟩ := hc
  have t0 : t ≠ 0 := hF.self_of_nhds.2
  have d0 : c + d * t ^ 2 ≠ 0 := right_ne_zero_of_mul hF.self_of_nhds.1.2
  have B0 : √(|b| / |a|) ≠ 0 := (Real.sqrt_pos.2 (div_pos (abs_pos.2 hb) (abs_pos.2 ha))).ne'
  have q : ∀ v : ℝ, √|-1 * b * v ^ 2 * a⁻¹| = √(|b| / |a|) * |v| := fun v => by
    rw [show |-1 * b * v ^ 2 * a⁻¹| = |b| / |a| * |v| ^ 2 by
      rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_pow]; simp only [abs_neg, abs_one, one_mul]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg v)]
  have t1 := abs_ne_zero.2 t0
  obtain ⟨s0, s4, sd, sp⟩ := rpow_unit_fraction_facts (q := 1 * 4⁻¹) 4 hu.self_of_nhds (by norm_num)
  have dy : HasDerivAt (fun v : ℝ => (a + b * v ^ 2) ^ (1 * 4⁻¹ : ℝ))
      (b * (2 * t) * (1 * 4⁻¹) * (a + b * t ^ 2) ^ (1 * 4⁻¹ - 1 : ℝ)) t := by
    have h := (((hasDerivAt_pow 2 t).const_mul b).const_add a).rpow_const (p := 1 * 4⁻¹) (.inl hu.self_of_nhds.ne')
    simpa using h
  have e1 : 1 + -1 * (a + b * t ^ 2) * a⁻¹ = -1 * b * t ^ 2 * a⁻¹ := by field_simp; ring
  have e2 : b * c + -1 * a * d + d * (a + b * t ^ 2) = b * (c + d * t ^ 2) := by ring
  refine ⟨_, _, 2 * √(|b| / |a|) * (|t| / t), dy, hu.mono fun v hv => .inr (.inl hv), fun v => rfl, ?_, ?_, ?_⟩
  · have hw : Continuous fun w : ℝ => √|1 + -1 * w ^ 4 * a⁻¹| * (b * c + -1 * a * d + d * w ^ 4) := by fun_prop
    refine (hw.continuousAt.eventually_ne (y := 0) ?_).mono fun w h => ⟨ha, h⟩
    rw [s4, e1, e2, q]
    exact mul_ne_zero (mul_ne_zero B0 t1) (mul_ne_zero hb d0)
  · rw [s4, e1, e2, q, sd]
    generalize (a + b * t ^ 2) ^ (1 * 4⁻¹ : ℝ) = s at *
    rw [← s4]
    field_simp
    norm_num
  · filter_upwards [eventually_abs_eq_sign_mul t0] with v ⟨v0, hv⟩ Φ
    refine ⟨⟨ha, v0⟩, ?_⟩
    rw [q, hv]
    field_simp

theorem rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionCorrected.heads rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionCorrected.heads], fun E _ => ⟨excludedPointsAreIsolated_x _ _, rubi01_01_02_03Rule032OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialSubstitutionCorrected_holds_real_with_heads_aux E⟩⟩

theorem rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionCorrected_holds_real_with_heads_aux (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionCorrected.conditions
      (undefinedAtZerosOf rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionCorrected.body rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionCorrected.excluded) rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionCorrected.result rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionCorrected.integrals
      rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionCorrected.substs := by
  refine (InterpretationLaws.realWithHeads E).substitution_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionCorrected, rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitution, undefinedAtZerosOf] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := hF.mono fun v hv =>
    real_base_pos 3 4 (by decide) (by norm_num) (InterpretationLaws.of_int_or_of_not_dvd 3 4 (by decide) (by norm_num) hv.1.1)
  obtain ⟨ha, hb⟩ := hc
  have t0 : t ≠ 0 := hF.self_of_nhds.2
  have d0 : c + d * t ^ 2 ≠ 0 := right_ne_zero_of_mul hF.self_of_nhds.1.2
  have B0 : √(|b| / |a|) ≠ 0 := (Real.sqrt_pos.2 (div_pos (abs_pos.2 hb) (abs_pos.2 ha))).ne'
  have q : ∀ v : ℝ, √|-1 * b * v ^ 2 * a⁻¹| = √(|b| / |a|) * |v| := fun v => by
    rw [show |-1 * b * v ^ 2 * a⁻¹| = |b| / |a| * |v| ^ 2 by
      rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_pow]; simp only [abs_neg, abs_one, one_mul]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg v)]
  have t1 := abs_ne_zero.2 t0
  obtain ⟨s0, s4, sd, sp⟩ := rpow_unit_fraction_facts (q := 1 * 4⁻¹) 4 hu.self_of_nhds (by norm_num)
  have dy : HasDerivAt (fun v : ℝ => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  refine ⟨_, _, √(|b| / |a|) * (|t| / t) * 2⁻¹, dy, .of_forall fun _ => trivial, fun v => rfl, ?_, ?_, ?_⟩
  · have hw : Continuous fun w : ℝ => √|-1 * b * w * a⁻¹| := by fun_prop
    have hz : Continuous fun w : ℝ => a + b * w := by fun_prop
    have hd : Continuous fun w : ℝ => c + d * w := by fun_prop
    filter_upwards [hw.continuousAt.eventually_ne (y := 0) (by rw [q]; exact mul_ne_zero B0 t1),
      hz.continuousAt.eventually_const_lt hu.self_of_nhds, hd.continuousAt.eventually_ne (y := 0) d0] with w h1 h2 h3
    exact ⟨⟨ha, .inr (.inl h2)⟩, mul_ne_zero (mul_ne_zero h1 (Real.rpow_pos_of_pos h2 _).ne') h3⟩
  · rw [q]
    have := (Real.rpow_pos_of_pos hu.self_of_nhds (3 * 4⁻¹)).ne'
    field_simp
  · filter_upwards [eventually_abs_eq_sign_mul t0] with v ⟨v0, hv⟩ Φ
    refine ⟨⟨ha, mul_ne_zero two_ne_zero v0⟩, ?_⟩
    rw [q, hv]
    field_simp

theorem rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionCorrected.heads rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionCorrected.heads], fun E _ => ⟨excludedPointsAreIsolated_x _ _, rubi01_01_02_03Rule034OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialSubstitutionCorrected_holds_real_with_heads_aux E⟩⟩

end OSR.Rubi
