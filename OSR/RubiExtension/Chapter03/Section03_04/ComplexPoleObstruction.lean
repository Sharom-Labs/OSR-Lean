module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! # Why local simple-pole charts cannot in general be glued -/

namespace OSR.RubiExtension.Logarithms

open Complex Metric

/-- A nonzero numerator at a simple pole forbids a single-valued primitive
on any full circle surrounding the pole in a disc of regular numerators. -/
theorem no_primitive_on_circle_of_simple_pole {c : ℂ} {R : ℝ} {L : ℂ → ℂ}
    (hR : 0 < R) (hL : DifferentiableOn ℂ L (closedBall c R)) (hLc : L c ≠ 0) :
    ¬ ∃ F : ℂ → ℂ, ∀ z ∈ sphere c R, HasDerivAt F (L z / (z - c)) z := by
  rintro ⟨F, hF⟩
  have hzero := circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR.le
    (fun z hz => (hF z hz).hasDerivWithinAt)
  have hcauchy := hL.circleIntegral_sub_inv_smul (mem_ball_self hR)
  simp only [smul_eq_mul, ← div_eq_inv_mul] at hcauchy
  rw [hcauchy] at hzero
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hLc) hzero

/-- A regular source circle for a K rule, with `L = Log[1+x^2]` and
pole at `x = 1`. The principal logarithm in the source is regular on
the entire closed disc of radius `1/4`. -/
theorem log_quadratic_pole_no_primitive_on_circle :
    ¬ ∃ F : ℂ → ℂ, ∀ z ∈ sphere (1 : ℂ) (1/4),
      HasDerivAt F (Complex.log (1 + z ^ 2) / (z - 1)) z := by
  refine no_primitive_on_circle_of_simple_pole (by norm_num) ?_ ?_
  · intro z hz
    have hn : ‖z - 1‖ ≤ 1/4 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
    have hi : |z.im| ≤ 1/4 := by simpa using (abs_im_le_norm (z - 1)).trans hn
    have hcut : 1 + z ^ 2 ∈ Complex.slitPlane := by
      left
      simp only [add_re, one_re, pow_two, mul_re]
      nlinarith [(abs_le.mp hi).1, (abs_le.mp hi).2, sq_nonneg z.re,
        mul_nonneg (show 0 ≤ 1/4 + z.im by linarith [(abs_le.mp hi).1])
          (show 0 ≤ 1/4 - z.im by linarith [(abs_le.mp hi).2])]
    exact (((Complex.hasDerivAt_log hcut).comp z
      (((hasDerivAt_id' z).pow 2).const_add 1)).differentiableAt).differentiableWithinAt
  · rw [one_pow, ← ofReal_one, ← ofReal_add, ← Complex.ofReal_log (by norm_num : 0 ≤ (1 : ℝ) + 1)]
    exact ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'

end OSR.RubiExtension.Logarithms
