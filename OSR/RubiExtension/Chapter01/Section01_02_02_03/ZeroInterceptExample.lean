module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section

namespace OSR.RubiExtension.Trinomials

open Filter Topology Real

/-- Work problem 37893 with zero intercept, on either real sheet. Squaring
leaves `1/(2 sqrt(1+u²))`; the conic chart `z=u+sqrt(1+u²)` leaves `1/(2z)`. -/
theorem zero_intercept_quotient_example {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun v : ℝ => (v / |v|) * log (v ^ 2 + sqrt (1 + v ^ 4)) / 2)
      (sqrt (x ^ 2) / sqrt (1 + x ^ 4)) x := by
  have hPhase : ∀ᶠ v in 𝓝 x, v / |v| = x / |x| := by
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [Iio_mem_nhds h] with v hv
      have hv : v < 0 := hv
      simp [abs_of_neg h, abs_of_neg hv, h.ne, hv.ne]
    · filter_upwards [Ioi_mem_nhds h] with v hv
      have hv : 0 < v := hv
      simp [abs_of_pos h, abs_of_pos hv, h.ne', hv.ne']
  have h := ((hasDerivAt_arsinh (x ^ 2)).comp x (hasDerivAt_pow 2 x)).const_mul (x / |x| / 2)
  refine (h.congr_of_eventuallyEq (f₁ := fun v => (v / |v|) * log (v ^ 2 + sqrt (1 + v ^ 4)) / 2)
      (hPhase.mono fun v hv => ?_)).congr_deriv ?_
  · change v / |v| * log (v ^ 2 + sqrt (1 + v ^ 4)) / 2 = x / |x| / 2 * arsinh (v ^ 2)
    rw [hv, arsinh, ← pow_mul]
    ring
  · simp only [pow_one, sqrt_sq_eq_abs, ← pow_mul, show 2 * 2 = (4 : ℕ) by decide]
    have hRoot : sqrt (1 + x ^ 4) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    field_simp [abs_ne_zero.2 hx, hRoot]
    rw [sq_abs]
    ring

end OSR.RubiExtension.Trinomials
