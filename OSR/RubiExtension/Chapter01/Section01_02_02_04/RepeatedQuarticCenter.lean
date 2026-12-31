module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace OSR.RubiExtension.Trinomials.RepeatedQuarticCenter

open Filter Topology

/-- Center the residual primitive before changing its sign. Without the
subtraction, the two sign charts need not agree at the root. -/
noncomputable def glued (B F : ℝ → ℝ) (t : ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ B x then F x - F t else -(F x - F t)

/-- At the anchor, the sign change preserves a zero derivative, even if
the factor changes sign there. -/
theorem glued_hasDerivAt_anchor {B F : ℝ → ℝ} {t : ℝ}
    (hF : HasDerivAt F 0 t) : HasDerivAt (glued B F t) 0 t := by
  rw [hasDerivAt_iff_tendsto] at hF ⊢
  have h0 : glued B F t t = 0 := by simp [glued]
  simp only [h0, smul_zero, sub_zero, Real.norm_eq_abs] at hF ⊢
  have h (v : ℝ) : |glued B F t v| = |F v - F t| := by
    simp only [glued]
    split <;> simp [abs_sub_comm]
  simp only [h]
  exact hF

private theorem signed_odd_pow (n : ℕ) (b : ℝ) (hb : b < 0) :
    |b|^(2*n+1) = -(b^(2*n+1)) := by
  rw [abs_of_neg hb]
  exact (show Odd (2*n+1) from ⟨n, rfl⟩).neg_pow b

/-- Away from the zero the same expression differentiates to the
absolute odd power, leaving the regular carrier untouched. -/
theorem glued_hasDerivAt_off_root {B F : ℝ → ℝ} {r x A : ℝ} (n : ℕ)
    (hB : ContinuousAt B x) (hx : B x ≠ 0)
    (hF : HasDerivAt F (B x^(2*n+1)*A) x) :
    HasDerivAt (glued B F r) (|B x|^(2*n+1)*A) x := by
  rcases hx.lt_or_gt with h | h
  · rw [signed_odd_pow n _ h]
    have hd := (hF.sub_const (F r)).neg
    refine (hd.congr_deriv (by rw [← neg_mul])).congr_of_eventuallyEq ?_
    filter_upwards [hB.eventually_lt continuousAt_const h] with v hv
    exact ite_eq_right (not_le.mpr hv)
  · rw [abs_of_pos h]
    refine (hF.sub_const (F r)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hB h] with v hv
    exact ite_eq_left hv.le

/-- The repeated quartic with positive half order is regular at the zero
of the doubled factor: the original real power is an absolute odd power.
The scale `c` stays outside the gluing. -/
theorem glued_quartic {B F A : ℝ → ℝ} {r x c : ℝ} (n : ℕ)
    (hc : 0 < c) (hB : ContinuousAt B x) (hr : B x = 0 → x = r)
    (hF : HasDerivAt F (B x^(2*n+1)*A x) x) :
    HasDerivAt (fun y => c^((n : ℝ)+1/2) * glued B F r y)
      ((c*(B x)^2)^((n : ℝ)+1/2)*A x) x := by
  let p : ℝ := (n : ℝ)+1/2
  have hpower : ((B x)^2)^p = |B x|^(2*n+1) := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    have hp : 2*p = ((2*n+1 : ℕ) : ℝ) := by dsimp [p]; push_cast; ring
    rw [hp, Real.rpow_natCast]
  have hg : HasDerivAt (glued B F r) (|B x|^(2*n+1)*A x) x := by
    by_cases hx : B x = 0
    · have hh : HasDerivAt F 0 x := by simpa [hx] using hF
      have he := hr hx
      have h := glued_hasDerivAt_anchor (B := B) hh
      rw [← he]
      simpa [hx] using h
    · exact glued_hasDerivAt_off_root n hB hx hF
  refine (hg.const_mul (c^p)).congr_deriv ?_
  change c^p*(|B x|^(2*n+1)*A x) = (c*(B x)^2)^p*A x
  rw [Real.mul_rpow hc.le (sq_nonneg _), hpower, mul_assoc]

/-- At zero discriminant the chart factor is `x²-r²` at either real
root `r`. The same centered primitive works throughout the corresponding
half-line, including the common endpoint when `r=0`. -/
theorem glued_at_real_root {a b c r x : ℝ} {F A : ℝ → ℝ} (n : ℕ)
    (hc : 0 < c) (hdiscr : b^2 = 4*a*c) (hr : 2*c*r^2 = -b)
    (hside : 0 ≤ x*r)
    (hF : HasDerivAt F ((x^2-r^2)^(2*n+1)*A x) x) :
    HasDerivAt (fun y => c^((n : ℝ)+1/2) * glued (fun v => v^2-r^2) F r y)
      ((a+b*x^2+c*x^4)^((n : ℝ)+1/2)*A x) x := by
  have hb : b = -(2*c*r^2) := by linarith
  have ha : a = c*r^4 := by
    have h : 4*c*(a-c*r^4) = 0 := by rw [hb] at hdiscr; linear_combination -hdiscr
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))
  have hQ : a+b*x^2+c*x^4 = c*(x^2-r^2)^2 := by rw [ha, hb]; ring
  rw [hQ]
  have hzero (h : x^2-r^2 = 0) : x = r := by
    have hf : (x-r)*(x+r) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hf with hf | hf
    · exact sub_eq_zero.mp hf
    · have he : x = -r := eq_neg_of_add_eq_zero_left hf
      rw [he, neg_mul] at hside
      have hr0 : r = 0 := by nlinarith [sq_nonneg r]
      simp [he, hr0]
  exact glued_quartic (B := fun v => v^2-r^2) (A := A) n hc (by fun_prop) hzero hF

/-- A repeated quartic pilot example, including the root `x = 1`.
The polynomial primitive is centered at its value `-2/3`. -/
theorem glued_example {x : ℝ} (hx : 0 < x) :
    HasDerivAt (glued (fun y => y^2-1) (fun y => y^3/3-y) 1)
      (((x^2-1)^2)^(1/2 : ℝ)) x := by
  have hd : HasDerivAt (fun y : ℝ => y^3/3-y) (x^2-1) x := by
    refine (((hasDerivAt_pow 3 x).div_const 3).sub (hasDerivAt_id x)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    ring
  have h := glued_quartic (B := fun y : ℝ => y^2-1) (A := fun _ => (1 : ℝ))
      (r := 1) (x := x) (c := 1) 0 zero_lt_one (by fun_prop)
      (fun he => by nlinarith) (by simpa using hd)
  simpa only [Nat.cast_zero, zero_add, Real.one_rpow, one_mul, mul_one] using h

end OSR.RubiExtension.Trinomials.RepeatedQuarticCenter
