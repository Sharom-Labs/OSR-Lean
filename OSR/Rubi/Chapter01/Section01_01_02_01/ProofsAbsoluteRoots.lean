module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedCubeRoots
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRules002To033
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Section 1.1.2.1: substitutions with a cube or fourth root, with absolute values -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit OSR.Rubi.Stated.Common

theorem rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionCorrected_holds_real_with_heads_aux (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionCorrected.conditions
      (undefinedAtZerosOf rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionCorrected.body rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionCorrected.excluded) rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionCorrected.result rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionCorrected.integrals
      rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionCorrected.substs := by
  refine (InterpretationLaws.realWithHeads E).substitution_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionCorrected, rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitution, undefinedAtZerosOf] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := hF.mono fun v hv =>
    real_base_pos 1 3 (by decide) (by norm_num) (InterpretationLaws.of_int_or_of_not_dvd 1 3 (by decide) (by norm_num) hv.1.1)
  have t0 : t ≠ 0 := hF.self_of_nhds.2
  obtain ⟨s0, s3, sd, sp⟩ := rpow_unit_fraction_facts (q := 1 * 3⁻¹) 3 hu.self_of_nhds (by norm_num)
  have dy : HasDerivAt (fun v : ℝ => (a + b * v ^ 2) ^ (1 * 3⁻¹ : ℝ))
      (b * (2 * t) * (1 * 3⁻¹) * (a + b * t ^ 2) ^ (1 * 3⁻¹ - 1 : ℝ)) t := by
    have h := (((hasDerivAt_pow 2 t).const_mul b).const_add a).rpow_const (p := 1 * 3⁻¹) (.inl hu.self_of_nhds.ne')
    simpa using h
  have q : ∀ v : ℝ, √|b * v ^ 2| = √|b| * |v| := fun v => by
    rw [abs_mul, Real.sqrt_mul (abs_nonneg b), abs_pow, Real.sqrt_sq (abs_nonneg v)]
  have b0 : √|b| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hc)).ne'
  have e : ∀ w : ℝ, w ^ 3 = a + b * t ^ 2 → -1 * a + w ^ 3 = b * t ^ 2 := fun w h => by rw [h]; ring
  refine ⟨_, _, 3 * √|b| * (|t| / t) * (2 * b)⁻¹, dy, hu.mono fun v hv => .inr (.inl hv), fun v => rfl, ?_, ?_, ?_⟩
  · have hw : Continuous fun w : ℝ => √|-1 * a + w ^ 3| := by fun_prop
    refine hw.continuousAt.eventually_ne ?_
    rw [e _ s3, q]
    exact mul_ne_zero b0 (abs_ne_zero.2 t0)
  · rw [e _ s3, q, sd]
    
    generalize (a + b * t ^ 2) ^ (1 * 3⁻¹ : ℝ) = s at *
    have := abs_ne_zero.2 t0
    rw [← s3]
    field_simp
  · filter_upwards [eventually_abs_eq_sign_mul t0] with v ⟨v0, hv⟩ Φ
    refine ⟨mul_ne_zero (mul_ne_zero two_ne_zero hc) v0, ?_⟩
    rw [q, hv]
    field_simp

theorem rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionCorrected.heads rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionCorrected.heads], fun E _ => ⟨excludedPointsAreIsolated_x _ _, rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitutionCorrected_holds_real_with_heads_aux E⟩⟩

theorem rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionCorrected_holds_real_with_heads_aux (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionCorrected.conditions
      (undefinedAtZerosOf rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionCorrected.body rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionCorrected.excluded) rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionCorrected.result rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionCorrected.integrals
      rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionCorrected.substs := by
  refine (InterpretationLaws.realWithHeads E).substitution_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionCorrected, rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitution, undefinedAtZerosOf] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := hF.mono fun v hv =>
    real_base_pos 2 3 (by decide) (by norm_num) (InterpretationLaws.of_int_or_of_not_dvd 2 3 (by decide) (by norm_num) hv.1.1)
  have t0 : t ≠ 0 := hF.self_of_nhds.2
  obtain ⟨s0, s3, sd, sp⟩ := rpow_unit_fraction_facts (q := 1 * 3⁻¹) 3 hu.self_of_nhds (by norm_num)
  have dy : HasDerivAt (fun v : ℝ => (a + b * v ^ 2) ^ (1 * 3⁻¹ : ℝ))
      (b * (2 * t) * (1 * 3⁻¹) * (a + b * t ^ 2) ^ (1 * 3⁻¹ - 1 : ℝ)) t := by
    have h := (((hasDerivAt_pow 2 t).const_mul b).const_add a).rpow_const (p := 1 * 3⁻¹) (.inl hu.self_of_nhds.ne')
    simpa using h
  have q : ∀ v : ℝ, √|b * v ^ 2| = √|b| * |v| := fun v => by
    rw [abs_mul, Real.sqrt_mul (abs_nonneg b), abs_pow, Real.sqrt_sq (abs_nonneg v)]
  have b0 : √|b| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hc)).ne'
  have e : ∀ w : ℝ, w ^ 3 = a + b * t ^ 2 → -1 * a + w ^ 3 = b * t ^ 2 := fun w h => by rw [h]; ring
  refine ⟨_, _, 3 * √|b| * (|t| / t) * (2 * b)⁻¹, dy, hu.mono fun v hv => .inr (.inl hv), fun v => rfl, ?_, ?_, ?_⟩
  · have hw : Continuous fun w : ℝ => √|-1 * a + w ^ 3| := by fun_prop
    refine hw.continuousAt.eventually_ne ?_
    rw [e _ s3, q]
    exact mul_ne_zero b0 (abs_ne_zero.2 t0)
  · rw [e _ s3, q, sd]
    rw [sp 2 (2 * 3⁻¹) (by norm_num)]
    generalize (a + b * t ^ 2) ^ (1 * 3⁻¹ : ℝ) = s at *
    have := abs_ne_zero.2 t0
    rw [← s3]
    field_simp
  · filter_upwards [eventually_abs_eq_sign_mul t0] with v ⟨v0, hv⟩ Φ
    refine ⟨mul_ne_zero (mul_ne_zero two_ne_zero hc) v0, ?_⟩
    rw [q, hv]
    field_simp

theorem rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionCorrected.heads rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionCorrected.heads], fun E _ => ⟨excludedPointsAreIsolated_x _ _, rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitutionCorrected_holds_real_with_heads_aux E⟩⟩

theorem rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected_holds_real_with_heads_aux (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected.conditions
      rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected.body rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected.result rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected.integrals
      rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected.substs := by
  refine (InterpretationLaws.realWithHeads E).substitution_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected, rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := hF.mono fun v hv =>
    real_base_pos 7 6 (by decide) (by norm_num) (InterpretationLaws.of_int_or_of_not_dvd 7 6 (by decide) (by norm_num) hv.1)
  have a1 := abs_pos.2 hc
  obtain ⟨α0, α3, -, αp⟩ := rpow_unit_fraction_facts (q := 1 * 3⁻¹) 3 a1 (by norm_num)
  have dy := hasDerivAt_div_sqrt_add_mul_sq (hu.self_of_nhds)
  have r : ∀ v, 0 < a + b * v ^ 2 → 1 + -1 * b * (v * (√(a + b * v ^ 2))⁻¹) ^ 2 = a * (a + b * v ^ 2)⁻¹ := fun v hv => by
    have := Real.sq_sqrt hv.le
    have h0 := (Real.sqrt_pos.2 hv).ne'
    rw [mul_pow, inv_pow, this]; field_simp; ring
  have p1 : ∀ v, 0 < a + b * v ^ 2 → 0 < |a * (a + b * v ^ 2)⁻¹| := fun v hv =>
    abs_pos.2 (mul_ne_zero hc (inv_ne_zero hv.ne'))
  have k : ∀ v, 0 < a + b * v ^ 2 → ∀ p : ℝ, |a * (a + b * v ^ 2)⁻¹| ^ p = |a| ^ p / (a + b * v ^ 2) ^ p := fun v hv p => by
    rw [abs_mul, abs_inv, abs_of_pos hv, ← div_eq_mul_inv, Real.div_rpow a1.le hv.le]
  refine ⟨_, _, a * |a|⁻¹ * (|a| ^ (2 * 3⁻¹ : ℝ))⁻¹, dy, hu.mono fun v hv => ⟨hv.le, (Real.sqrt_pos.2 hv).ne'⟩, fun v => rfl, ?_, ?_, ?_⟩
  · have hw : Continuous fun w : ℝ => |1 + -1 * b * w ^ 2| := by fun_prop
    have h0 := p1 t hu.self_of_nhds
    rw [← r t hu.self_of_nhds] at h0
    filter_upwards [hw.continuousAt.eventually_const_lt h0] with w hw
    exact ⟨.inr (.inl hw), (Real.rpow_pos_of_pos hw _).ne'⟩
  · obtain ⟨s0, s6, -, sp⟩ := rpow_unit_fraction_facts (q := 1 * 6⁻¹) 6 hu.self_of_nhds (by norm_num)
    have s3 : √(a + b * t ^ 2) = ((a + b * t ^ 2) ^ (1 * 6⁻¹ : ℝ)) ^ 3 := by
      rw [← sp 3 (1 / 2) (by norm_num), Real.sqrt_eq_rpow]
    rw [r t hu.self_of_nhds, k t hu.self_of_nhds, sp 7 (7 * 6⁻¹) (by norm_num), sp 2 (1 * 3⁻¹) (by norm_num), s3, αp 2 (2 * 3⁻¹) (by norm_num)]
    generalize (a + b * t ^ 2) ^ (1 * 6⁻¹ : ℝ) = s at *
    generalize |a| ^ (1 * 3⁻¹ : ℝ) = α at *
    have sg : a * |a|⁻¹ * a = α ^ 3 := by rw [α3]; field_simp; exact (sq_abs a).symm
    rw [show a * |a|⁻¹ = α ^ 3 / a from (eq_div_iff hc).2 sg]
    field_simp
  · filter_upwards [hu] with v hv Φ
    have h1 := (Real.rpow_pos_of_pos hv (2 * 3⁻¹)).ne'
    have h2 := (Real.rpow_pos_of_pos (p1 v hv) (2 * 3⁻¹)).ne'
    have h3 := (Real.rpow_pos_of_pos a1 (2 * 3⁻¹)).ne'
    refine ⟨⟨a1.ne', ⟨.inr (.inl hv), hv.ne', .inr (.inl (p1 v hv))⟩, mul_ne_zero h1 h2⟩, ?_⟩
    rw [k v hv] at h2 ⊢
    field_simp

theorem rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected.heads rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected.heads], fun E _ => rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected_holds_real_with_heads_aux E⟩

theorem rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected_holds_real_with_heads_aux (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected.conditions
      rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected.body rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected.result rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected.integrals
      rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected.substs := by
  refine (InterpretationLaws.realWithHeads E).substitution_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected, rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitution] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := hF.mono fun v hv =>
    real_base_pos 5 6 (by decide) (by norm_num) (InterpretationLaws.of_int_or_of_not_dvd 5 6 (by decide) (by norm_num) hv.1)
  have a1 := abs_pos.2 hc
  obtain ⟨α0, α3, -, αp⟩ := rpow_unit_fraction_facts (q := 1 * 3⁻¹) 3 a1 (by norm_num)
  have dy := hasDerivAt_div_sqrt_add_mul_sq (hu.self_of_nhds)
  have r : ∀ v, 0 < a + b * v ^ 2 → 1 + -1 * b * (v * (√(a + b * v ^ 2))⁻¹) ^ 2 = a * (a + b * v ^ 2)⁻¹ := fun v hv => by
    have := Real.sq_sqrt hv.le
    have h0 := (Real.sqrt_pos.2 hv).ne'
    rw [mul_pow, inv_pow, this]; field_simp; ring
  have p1 : ∀ v, 0 < a + b * v ^ 2 → 0 < |a * (a + b * v ^ 2)⁻¹| := fun v hv =>
    abs_pos.2 (mul_ne_zero hc (inv_ne_zero hv.ne'))
  have k : ∀ v, 0 < a + b * v ^ 2 → ∀ p : ℝ, |a * (a + b * v ^ 2)⁻¹| ^ p = |a| ^ p / (a + b * v ^ 2) ^ p := fun v hv p => by
    rw [abs_mul, abs_inv, abs_of_pos hv, ← div_eq_mul_inv, Real.div_rpow a1.le hv.le]
  refine ⟨_, _, a * |a|⁻¹ * (|a| ^ (1 * 3⁻¹ : ℝ))⁻¹, dy, hu.mono fun v hv => ⟨hv.le, (Real.sqrt_pos.2 hv).ne'⟩, fun v => rfl, ?_, ?_, ?_⟩
  · have hw : Continuous fun w : ℝ => |1 + -1 * b * w ^ 2| := by fun_prop
    have h0 := p1 t hu.self_of_nhds
    rw [← r t hu.self_of_nhds] at h0
    filter_upwards [hw.continuousAt.eventually_const_lt h0] with w hw
    exact ⟨.inr (.inl hw), (Real.rpow_pos_of_pos hw _).ne'⟩
  · obtain ⟨s0, s6, -, sp⟩ := rpow_unit_fraction_facts (q := 1 * 6⁻¹) 6 hu.self_of_nhds (by norm_num)
    have s3 : √(a + b * t ^ 2) = ((a + b * t ^ 2) ^ (1 * 6⁻¹ : ℝ)) ^ 3 := by
      rw [← sp 3 (1 / 2) (by norm_num), Real.sqrt_eq_rpow]
    rw [r t hu.self_of_nhds, k t hu.self_of_nhds, sp 5 (5 * 6⁻¹) (by norm_num), sp 4 (2 * 3⁻¹) (by norm_num), s3, αp 2 (2 * 3⁻¹) (by norm_num)]
    generalize (a + b * t ^ 2) ^ (1 * 6⁻¹ : ℝ) = s at *
    generalize |a| ^ (1 * 3⁻¹ : ℝ) = α at *
    have sg : a * |a|⁻¹ * a = α ^ 3 := by rw [α3]; field_simp; exact (sq_abs a).symm
    rw [show a * |a|⁻¹ = α ^ 3 / a from (eq_div_iff hc).2 sg]
    field_simp
  · filter_upwards [hu] with v hv Φ
    have h1 := (Real.rpow_pos_of_pos hv (1 * 3⁻¹)).ne'
    have h2 := (Real.rpow_pos_of_pos (p1 v hv) (1 * 3⁻¹)).ne'
    have h3 := (Real.rpow_pos_of_pos a1 (1 * 3⁻¹)).ne'
    refine ⟨⟨a1.ne', ⟨⟨hv.ne', .inr (.inl (p1 v hv))⟩, .inr (.inl hv)⟩, mul_ne_zero h2 h1⟩, ?_⟩
    rw [k v hv] at h2 ⊢
    field_simp

theorem rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected.heads rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected.heads], fun E _ => rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitutionCorrected_holds_real_with_heads_aux E⟩

end OSR.Rubi
