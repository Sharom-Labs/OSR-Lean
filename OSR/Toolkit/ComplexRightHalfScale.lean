module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Core.Rule
import OSR.Toolkit.BinomialHypergeometric

@[expose] public section

/-!
# Principal powers of two right-half-plane factors

The distance comparison to ±1 writes the right half-plane with the existing
absolute-value and order heads. It avoids a special real-part condition.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- The right half-plane expressed as a comparison of real distances. -/
def rightHalfPlaneScale (s : String) : Condition :=
  .gt (.app1 .abs (.app2 .add (.var s) (.int 1))) (.app1 .abs (.app2 .add (.var s) (.int (-1))))

theorem re_pos_of_norm_sub_lt_norm_add {a : ℂ} (h : ‖a - 1‖ < ‖a + 1‖) : 0 < a.re := by
  have hsq : ‖a - 1‖ ^ 2 < ‖a + 1‖ ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) (by decide)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
    Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im, sub_zero, add_zero] at hsq
  nlinarith

theorem complex_cpow_mul_of_re_pos {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) (p : ℂ) :
    (a * w) ^ p = a ^ p * w ^ p := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have ha' := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl ha))
  have hw' := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hw))
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hw0),
    Complex.log_mul ha0 hw0 ⟨by linarith [ha'.1, hw'.1], by linarith [ha'.2, hw'.2]⟩,
    add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero ha0, ← Complex.cpow_def_of_ne_zero hw0]

theorem re_one_add_mul_cpow_pos {v n d : ℂ} (hv : v ≠ 0) (hi : n.im = 0)
    (hn : 0 < n.re) (hn' : 2 * n.re < 1) (hd : 0 < d.re) (hdi : d.im = 0) :
    0 < (1 + d * v ^ n).re := by
  simpa only [Complex.add_re, Complex.mul_re, Complex.one_re, hdi, zero_mul, sub_zero] using
    add_pos zero_lt_one (mul_pos hd (cpow_re_pos_of_small_order hv hi hn hn'))

end OSR.Toolkit
