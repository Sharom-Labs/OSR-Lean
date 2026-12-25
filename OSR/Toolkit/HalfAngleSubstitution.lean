module

public import OSR.HeadSemantics
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The sine and cosine in terms of a half angle

The formulas for the substitutions `tan(u/2)`, `cot(u/2)`, `tan(u/2 + π/4)`, and `cot(u/2 + π/4)`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- The sine and cosine of `u` in terms of `u/2`. -/
structure HalfAngleLaws {𝕜 : Type} [Field 𝕜] (I : FieldInterpretation 𝕜) : Prop where
  sin : ∀ u, I.sin u = 2 * I.sin (u * 2⁻¹) * I.cos (u * 2⁻¹)
  cos : ∀ u, I.cos u = I.cos (u * 2⁻¹) ^ 2 - I.sin (u * 2⁻¹) ^ 2
  shift : ∀ u, I.sin (u + I.pi * 2⁻¹) = I.cos u

/-- The sine and cosine of `u` in terms of `u/2 + π/4`. -/
structure HalfAnglePlusQuarterPiLaws {𝕜 : Type} [Field 𝕜] (I : FieldInterpretation 𝕜) : Prop where
  sin : ∀ u, I.sin u = I.sin (u * 2⁻¹ + I.pi * 4⁻¹) ^ 2 - I.cos (u * 2⁻¹ + I.pi * 4⁻¹) ^ 2
  cos : ∀ u, I.cos u = 2 * I.sin (u * 2⁻¹ + I.pi * 4⁻¹) * I.cos (u * 2⁻¹ + I.pi * 4⁻¹)

theorem halfAngleLaws_real {E : HeadInterpretation ℝ} : HalfAngleLaws (FieldInterpretation.real.withHeadInterpretation E) where
  sin u := by
    show Real.sin u = 2 * Real.sin (u * 2⁻¹) * Real.cos (u * 2⁻¹)
    rw [← Real.sin_two_mul]; ring_nf
  cos u := by
    show Real.cos u = Real.cos (u * 2⁻¹) ^ 2 - Real.sin (u * 2⁻¹) ^ 2
    rw [← Real.cos_two_mul']; ring_nf
  shift u := by
    show Real.sin (u + Real.pi * 2⁻¹) = Real.cos u
    rw [← div_eq_mul_inv, Real.sin_add_pi_div_two]

theorem halfAngleLaws_complex {E : HeadInterpretation ℂ} : HalfAngleLaws (FieldInterpretation.complex.withHeadInterpretation E) where
  sin u := by
    show Complex.sin u = 2 * Complex.sin (u * 2⁻¹) * Complex.cos (u * 2⁻¹)
    rw [← Complex.sin_two_mul]; ring_nf
  cos u := by
    show Complex.cos u = Complex.cos (u * 2⁻¹) ^ 2 - Complex.sin (u * 2⁻¹) ^ 2
    rw [← Complex.cos_two_mul']; ring_nf
  shift u := by
    show Complex.sin (u + (Real.pi : ℂ) * 2⁻¹) = Complex.cos u
    rw [← div_eq_mul_inv, Complex.sin_add_pi_div_two]

theorem halfAnglePlusQuarterPiLaws_real {E : HeadInterpretation ℝ} : HalfAnglePlusQuarterPiLaws (FieldInterpretation.real.withHeadInterpretation E) where
  sin u := by
    show Real.sin u = Real.sin (u * 2⁻¹ + Real.pi * 4⁻¹) ^ 2 - Real.cos (u * 2⁻¹ + Real.pi * 4⁻¹) ^ 2
    rw [← neg_sub, ← Real.cos_two_mul', show 2 * (u * 2⁻¹ + Real.pi * 4⁻¹) = u + Real.pi / 2 by ring, Real.cos_add_pi_div_two, neg_neg]
  cos u := by
    show Real.cos u = 2 * Real.sin (u * 2⁻¹ + Real.pi * 4⁻¹) * Real.cos (u * 2⁻¹ + Real.pi * 4⁻¹)
    rw [← Real.sin_two_mul, show 2 * (u * 2⁻¹ + Real.pi * 4⁻¹) = u + Real.pi / 2 by ring, Real.sin_add_pi_div_two]

theorem halfAnglePlusQuarterPiLaws_complex {E : HeadInterpretation ℂ} : HalfAnglePlusQuarterPiLaws (FieldInterpretation.complex.withHeadInterpretation E) where
  sin u := by
    show Complex.sin u = Complex.sin (u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹) ^ 2 - Complex.cos (u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹) ^ 2
    rw [← neg_sub, ← Complex.cos_two_mul', show 2 * (u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹) = u + Real.pi / 2 by ring, Complex.cos_add_pi_div_two, neg_neg]
  cos u := by
    show Complex.cos u = 2 * Complex.sin (u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹) * Complex.cos (u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹)
    rw [← Complex.sin_two_mul, show 2 * (u * 2⁻¹ + (Real.pi : ℂ) * 4⁻¹) = u + Real.pi / 2 by ring, Complex.sin_add_pi_div_two]

end OSR.Toolkit
