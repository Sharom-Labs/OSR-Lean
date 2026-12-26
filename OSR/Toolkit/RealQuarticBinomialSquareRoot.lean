module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import OSR.Toolkit.MathlibImports
import OSR.Toolkit.QuarticBinomialSquareRoot
import OSR.Toolkit.RealCubicBinomialSquareRoot

/-!
# The real antiderivative of `√(a + b x⁴)/(c + d x⁴)`

For `b c + a d = 0`, with a logarithm that continues the inverse hyperbolic tangent past `±1`.
-/

@[expose] public section

namespace OSR.Toolkit

open Filter Topology

/-- A quartic binomial with a constant term that is nowhere negative near a point is positive there. -/
theorem quartic_binomial_pos_of_eventually_nonneg {a b t : ℝ} (a0 : a ≠ 0) (h : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * v ^ 4) : 0 < a + b * t ^ 4 := by
  refine lt_of_le_of_ne h.self_of_nhds fun e => a0 ?_
  have hA : HasDerivAt (fun v : ℝ => a + b * v ^ 4) (b * (4 * t ^ 3)) t := by simpa using (((hasDerivAt_id' t).fun_pow 4).const_mul b).const_add a
  have hm : IsLocalMin (fun v : ℝ => a + b * v ^ 4) t := by filter_upwards [h] with v hv; rwa [← e]
  linear_combination -e - 4⁻¹ * t * hm.hasDerivAt_eq_zero hA

/-- The antiderivative holds at every point where `a + b x⁴ > 0`: the argument of the logarithm is neither `0` nor undefined. -/
theorem real_quartic_square_root {a b c d q t : ℝ} (hq : q ^ 4 = -(a * b)) (h : b * c + a * d = 0) (a0 : a ≠ 0) (c0 : c ≠ 0) (q0 : q ≠ 0)
    (hu : 0 < a + b * t ^ 4) (J0 : c + d * t ^ 4 ≠ 0) :
    1 + q * t * (a + -1 * (q ^ 2 * t ^ 2)) * (a * √(a + b * t ^ 4))⁻¹ ≠ 0 ∧ 1 + -1 * (q * t * (a + -1 * (q ^ 2 * t ^ 2)) * (a * √(a + b * t ^ 4))⁻¹) ≠ 0 ∧
    HasDerivAt (fun v => a * (2 * c * q)⁻¹ * Real.arctan (q * v * (a + 1 * (q ^ 2 * v ^ 2)) * (a * √(a + b * v ^ 4))⁻¹) +
        a * (2 * c * q)⁻¹ * (2⁻¹ * Real.log ((1 + q * v * (a + -1 * (q ^ 2 * v ^ 2)) * (a * √(a + b * v ^ 4))⁻¹) *
          (1 + -1 * (q * v * (a + -1 * (q ^ 2 * v ^ 2)) * (a * √(a + b * v ^ 4))⁻¹))⁻¹)))
      (√(a + b * t ^ 4) * (c + d * t ^ 4)⁻¹) t := by
  have r0 : √(a + b * t ^ 4) ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  have hr : √(a + b * t ^ 4) ^ 2 = a + b * t ^ 4 := Real.sq_sqrt hu.le
  have hA : HasDerivAt (fun v : ℝ => a + b * v ^ 4) (b * (4 * t ^ 3)) t := by simpa using (((hasDerivAt_id' t).fun_pow 4).const_mul b).const_add a
  have m0 : a - b * t ^ 4 ≠ 0 := fun h0 => J0 (by
    refine (mul_eq_zero.1 (?_ : a * (c + d * t ^ 4) = 0)).resolve_left a0
    linear_combination c * h0 + t ^ 4 * h)
  have E := quartic_square_root_square (ε := -1) (by norm_num) hq hr
  have z0 : a + -1 * (q ^ 2 * t ^ 2) ≠ 0 := fun h0 => mul_ne_zero a0 (pow_ne_zero 2 r0) (by
    linear_combination (a + q ^ 2 * t ^ 2) * h0 + a * hr + t ^ 4 * hq)
  have D0 : a * √(a + b * t ^ 4) ≠ 0 := mul_ne_zero a0 r0
  have h2 : 1 + -1 * (q * t * (a + -1 * (q ^ 2 * t ^ 2)) * (a * √(a + b * t ^ 4))⁻¹) ^ 2 ≠ 0 := by
    rw [show 1 + -1 * (q * t * (a + -1 * (q ^ 2 * t ^ 2)) * (a * √(a + b * t ^ 4))⁻¹) ^ 2 =
      ((a * √(a + b * t ^ 4)) ^ 2 + -1 * (q * t * (a + -1 * (q ^ 2 * t ^ 2))) ^ 2) * ((a * √(a + b * t ^ 4)) ^ 2)⁻¹ by
        rw [mul_pow (q * t * _), inv_pow, add_mul, mul_inv_cancel₀ (pow_ne_zero 2 D0), mul_assoc (-1 : ℝ)], E]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero a0 m0) z0) (inv_ne_zero (pow_ne_zero 2 D0))
  have h3 := h2
  rw [show 1 + -1 * (q * t * (a + -1 * (q ^ 2 * t ^ 2)) * (a * √(a + b * t ^ 4))⁻¹) ^ 2 =
    (1 + q * t * (a + -1 * (q ^ 2 * t ^ 2)) * (a * √(a + b * t ^ 4))⁻¹) * (1 + -1 * (q * t * (a + -1 * (q ^ 2 * t ^ 2)) * (a * √(a + b * t ^ 4))⁻¹)) by ring] at h3
  exact ⟨left_ne_zero_of_mul h3, right_ne_zero_of_mul h3,
    hasDerivAt_quartic_square_root (U := {0}ᶜ) (V := {0}ᶜ) (by simp) (by simp) (fun u _ => hasDerivAt_real_arctan_one_add_one_mul_sq u)
      (fun u hu => hasDerivAt_real_arctanh_logarithm u hu) hq h a0 c0 q0 (hA.sqrt hu.ne') r0 hr (by field_simp) J0
      (ne_of_gt (by positivity : (0 : ℝ) < _)) h2⟩

end OSR.Toolkit
