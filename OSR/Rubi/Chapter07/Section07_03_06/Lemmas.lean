module

public import OSR.Toolkit.InverseHyperbolicTangent
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Functions
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 7.3.6: `exp(n artanh(a x))` as a quotient of powers -/

namespace OSR.Rubi.Section07_03_06

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_inv_two_eq_none _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.intValue_real_inv_two_eq_none _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem _root_.OSR.Rubi.Section07.ExpMulArtanhLaws.real : Toolkit.ExpMulArtanhLaws FieldInterpretation.real PowerExtension.real where
  int u q h := by
    obtain ⟨h1, h2, -, -, h5⟩ := Toolkit.exp_two_mul_arctanh_and_factors_pos h
    exact ⟨Or.inl h1, Or.inl h2, h5 q⟩
  odd u q h := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := Toolkit.exp_two_mul_arctanh_and_factors_pos h
    refine ⟨Or.inl h1, Or.inl h2, ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), h3.le⟩,
      (Real.sqrt_pos.2 h3).ne', ?_⟩
    show Real.exp ((2 * q + 1) * _) = (1 + u) ^ (q + 1) * ((1 + -u) ^ q * √(1 + -(u ^ 2)))⁻¹
    rw [show 2 * q + 1 = 2 * (q + 2⁻¹) by ring, h5, h4, Real.sqrt_mul h1.le, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, show q + 1 = (q + 2⁻¹) + 1 / 2 by ring, Real.rpow_add h1 (q + 2⁻¹),
      show q + (2 : ℝ)⁻¹ = q + 1 / 2 by norm_num, Real.rpow_add h2]
    have := (Real.rpow_pos_of_pos h1 (1 / 2)).ne'
    field_simp
  split c u p q h hd := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := Toolkit.exp_two_mul_arctanh_and_factors_pos h
    have h6 := PowerAlgebraLaws.real.mul_base (1 + -(u ^ 2)) c p (Or.inr h3) (by rw [mul_comm]; exact hd)
    have hc : PowerExtension.real.powDefined c p := by
      rcases hd with hd | ⟨hd, k, hk⟩
      · exact Or.inl ((pos_iff_pos_of_mul_pos hd).2 h3)
      · exact Or.inr ⟨left_ne_zero_of_mul hd, k, hk⟩
    refine ⟨Or.inl h2, Or.inl h1, hc, ?_⟩
    rw [mul_comm c, (h6 hc).2]
    show (1 + -(u ^ 2)) ^ p * c ^ p * Real.exp _ =
      c ^ p * ((1 + -u) ^ (p + -q) * (1 + u) ^ (p + q))
    rw [h5, h4, Real.mul_rpow h1.le h2.le, Real.rpow_add h1, Real.rpow_add h2, Real.rpow_neg h2.le]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

end OSR.Rubi.Section07_03_06
