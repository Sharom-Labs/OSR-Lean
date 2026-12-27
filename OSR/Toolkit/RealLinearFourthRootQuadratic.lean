module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import OSR.Toolkit.FourthRootQuadratic
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.LinearFourthRootQuadratic
import OSR.Toolkit.RealCubicBinomialSquareRoot

/-!
# Real antiderivatives of `(a + b x²)^(-1/4)/(c + d x)` and `x (a + b x²)^(-3/4)/(c + d x)`

For `b c² + 2 a d² = 0`, with an argument of the inverse tangent that has no poles.
-/

@[expose] public section

namespace OSR.Toolkit

/-- The antiderivatives hold at every point of the domain: the inverse hyperbolic tangent is defined there, and the argument of the inverse tangent has no pole. -/
theorem real_linear_fourth_root {a b c d q t : ℝ} (hq : q ^ 4 = -a) (h : b * c ^ 2 + 2 * a * d ^ 2 = 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (q0 : 0 < q)
    (hu : 0 < a + b * t ^ 2) (L0 : c + d * t ≠ 0) :
    0 < (a + b * t ^ 2) ^ (4⁻¹ : ℝ) ∧ q ^ 2 * (c + d * t) + c * ((a + b * t ^ 2) ^ (4⁻¹ : ℝ)) ^ 2 ≠ 0 ∧
    (-1 < c * q * (a + b * t ^ 2) ^ (4⁻¹ : ℝ) * (q ^ 2 * (c + d * t) + c * ((a + b * t ^ 2) ^ (4⁻¹ : ℝ)) ^ 2)⁻¹ ∧
      c * q * (a + b * t ^ 2) ^ (4⁻¹ : ℝ) * (q ^ 2 * (c + d * t) + c * ((a + b * t ^ 2) ^ (4⁻¹ : ℝ)) ^ 2)⁻¹ < 1) ∧
    HasDerivAt (fun v => -(2 * d * q)⁻¹ * Real.arctan ((q ^ 2 * (c + d * v) - c * ((a + b * v ^ 2) ^ (4⁻¹ : ℝ)) ^ 2) * (c * q * (a + b * v ^ 2) ^ (4⁻¹ : ℝ))⁻¹) +
        -(2 * d * q)⁻¹ * Real.artanh (c * q * (a + b * v ^ 2) ^ (4⁻¹ : ℝ) * (q ^ 2 * (c + d * v) + c * ((a + b * v ^ 2) ^ (4⁻¹ : ℝ)) ^ 2)⁻¹))
      ((c + d * t) * (a + b * t ^ 2) ^ (4⁻¹ : ℝ))⁻¹ t ∧
    HasDerivAt (fun v => -(c * (2 * d ^ 2 * q ^ 3)⁻¹) * Real.arctan ((q ^ 2 * (c + d * v) - c * ((a + b * v ^ 2) ^ (4⁻¹ : ℝ)) ^ 2) * (c * q * (a + b * v ^ 2) ^ (4⁻¹ : ℝ))⁻¹) +
        c * (2 * d ^ 2 * q ^ 3)⁻¹ * Real.artanh (c * q * (a + b * v ^ 2) ^ (4⁻¹ : ℝ) * (q ^ 2 * (c + d * v) + c * ((a + b * v ^ 2) ^ (4⁻¹ : ℝ)) ^ 2)⁻¹))
      (t * ((c + d * t) * ((a + b * t ^ 2) ^ (4⁻¹ : ℝ)) ^ 3)⁻¹) t := by
  obtain ⟨w0, hw, hW⟩ := hasDerivAt_quadratic_fourth_root hu
  have hP := linear_fourth_root_squares hq h c0 hw
  have e : 2 * ((a + b * t ^ 2) ^ (4⁻¹ : ℝ)) ^ 3 * (b * t / (2 * ((a + b * t ^ 2) ^ (4⁻¹ : ℝ)) ^ 3)) = b * t := by
    have := w0.ne'
    field_simp
  have N0 : c * q * (a + b * t ^ 2) ^ (4⁻¹ : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero c0 q0.ne') w0.ne'
  have E1 : 0 < (q ^ 2 * (c + d * t) - c * ((a + b * t ^ 2) ^ (4⁻¹ : ℝ)) ^ 2) ^ 2 + (c * q * (a + b * t ^ 2) ^ (4⁻¹ : ℝ)) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero N0)
  have E2 : 0 < (q ^ 2 * (c + d * t) + c * ((a + b * t ^ 2) ^ (4⁻¹ : ℝ)) ^ 2) ^ 2 - (c * q * (a + b * t ^ 2) ^ (4⁻¹ : ℝ)) ^ 2 := by
    refine (pos_iff_pos_of_mul_pos ?_).1 E1
    rw [hP]
    positivity
  have n2 : q ^ 2 * (c + d * t) + c * ((a + b * t ^ 2) ^ (4⁻¹ : ℝ)) ^ 2 ≠ 0 := fun h0 => by
    rw [h0] at E2
    nlinarith [sq_nonneg (c * q * (a + b * t ^ 2) ^ (4⁻¹ : ℝ))]
  have h2 : 0 < 1 + -1 * (c * q * (a + b * t ^ 2) ^ (4⁻¹ : ℝ) * (q ^ 2 * (c + d * t) + c * ((a + b * t ^ 2) ^ (4⁻¹ : ℝ)) ^ 2)⁻¹) ^ 2 := by
    rw [mul_pow, inv_pow, neg_one_mul, ← sub_eq_add_neg, sub_pos, ← div_eq_mul_inv, div_lt_one (sq_pos_of_ne_zero n2)]
    linarith
  have h3 : |c * q * (a + b * t ^ 2) ^ (4⁻¹ : ℝ) * (q ^ 2 * (c + d * t) + c * ((a + b * t ^ 2) ^ (4⁻¹ : ℝ)) ^ 2)⁻¹| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]; linarith
  refine ⟨w0, n2, abs_lt.1 h3, hasDerivAt_linear_fourth_root_reciprocal (U := Set.Ioi 0) (by simp) (fun u _ => hasDerivAt_real_arctan_one_add_one_mul_sq u)
    (fun u hu => ?_) hq h c0 d0 q0.ne' hW w0.ne' L0 hw e n2 (Set.mem_Ioi.2 (by positivity)) h2⟩
  have h4 : |u| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]; linarith [Set.mem_Ioi.1 hu]
  simpa [sub_eq_add_neg] using hasDerivAt_artanh_of_mem (abs_lt.1 h4).1 (abs_lt.1 h4).2

end OSR.Toolkit
