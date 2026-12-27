module

public import OSR.Interp
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-!
# The principal arctangent over ℂ

`ComplexFunctions.arctan z = -i arctanh (i z)` and Mathlib's `Complex.arctan z = -(i/2) log ((1 + i z) / (1 - i z))` have
the same value wherever `1 + z²` is off `(-∞, 0]`, and on the upper cut.  On the lower cut, `z = -i y` with `y > 1`, Mathlib's
value is greater by `π`, so that it has the real part `π / 2` on both cuts, and it is not odd.
-/

namespace OSR

open Complex

/-- The logarithm in Mathlib's arctangent definition avoids its cut exactly
off the imaginary rays starting at `I` and `-I`, including the endpoints. -/
theorem arctan_log_mem_slitPlane_iff (z : ℂ) :
    (1 + z * I) / (1 - z * I) ∈ slitPlane ↔
      z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1) := by
  by_cases hx : z.re = 0
  · have hzI : z * I = -(z.im : ℂ) := by
      apply Complex.ext <;> simp [hx]
    rw [hzI]
    simp only [← sub_eq_add_neg, sub_neg_eq_add, hx, ne_eq, not_true_eq_false, false_or]
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_add, ← ofReal_div, ofReal_mem_slitPlane,
      div_pos_iff]
    constructor
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      exact Or.inl ⟨by linarith, by linarith⟩
  · refine iff_of_true (mem_slitPlane_iff.mpr (Or.inr ?_)) (Or.inl hx)
    have hd : 1 - z * I ≠ 0 := by
      intro he
      apply hx
      simpa [mul_I_im] using congrArg (fun w : ℂ => -w.im) he
    have him : ((1 + z * I) / (1 - z * I)).im = 2 * z.re / normSq (1 - z * I) := by
      rw [Complex.div_im]
      simp only [add_im, sub_im, add_re, sub_re, one_im, one_re, mul_I_re, mul_I_im]
      ring
    rw [him]
    exact div_ne_zero (mul_ne_zero (by norm_num) hx) (normSq_pos.mpr hd).ne'

/-- The logarithm of a quotient whose terms have arguments less than `π` apart. -/
theorem log_div_of_abs_arg_sub_lt_pi {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h1 : v.arg ≠ Real.pi)
    (h2 : |u.arg - v.arg| < Real.pi) : log (u / v) = log u - log v := by
  obtain ⟨h3, h4⟩ := abs_lt.1 h2
  rw [div_eq_mul_inv, (Complex.log_mul_eq_add_log_iff hu (inv_ne_zero hv)).2, Complex.log_inv _ h1,
    sub_eq_add_neg]
  rw [Complex.arg_inv, ite_eq_right h1]
  constructor <;> linarith

/-- `1 + z` and `1 - z` are not on opposite rays from `0`, unless `z` is on a cut. -/
theorem abs_argument_one_add_sub_argument_one_sub_lt_pi {z : ℂ} (h1 : 1 + z ∈ slitPlane) (h2 : 1 - z ∈ slitPlane) :
    |(1 + z).arg - (1 - z).arg| < Real.pi := by
  -- `(1 + z) + (1 - z) = 2` is on the ray between them
  have n1 := slitPlane_ne_zero h1
  have n2 := slitPlane_ne_zero h2
  have p1 := Complex.arg_mem_Ioc (1 + z)
  have p2 := Complex.arg_mem_Ioc (1 - z)
  have q1 := (Complex.mem_slitPlane_iff_arg.1 h1).1
  have q2 := (Complex.mem_slitPlane_iff_arg.1 h2).1
  obtain ⟨a, ha⟩ : ∃ a, a = (1 + z).arg := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (1 - z).arg := ⟨_, rfl⟩
  have r1 : 0 < ‖1 + z‖ := norm_pos_iff.2 n1
  have r2 : 0 < ‖1 - z‖ := norm_pos_iff.2 n2
  have hs1 : ‖1 + z‖ * Real.sin a = z.im := by rw [ha, Complex.norm_mul_sin_arg]; simp
  have hs2 : ‖1 - z‖ * Real.sin b = -z.im := by rw [hb, Complex.norm_mul_sin_arg]; simp
  have hc1 : ‖1 + z‖ * Real.cos a = 1 + z.re := by rw [ha, Complex.norm_mul_cos_arg]; simp
  have hc2 : ‖1 - z‖ * Real.cos b = 1 - z.re := by rw [hb, Complex.norm_mul_cos_arg]; simp
  have hs : ‖1 + z‖ * ‖1 - z‖ * Real.sin (a - b) = 2 * z.im := by
    rw [Real.sin_sub]
    linear_combination ‖1 - z‖ * Real.cos b * hs1 - ‖1 + z‖ * Real.cos a * hs2 + z.im * hc2 + z.im * hc1
  rw [← ha] at p1 q1 ⊢
  rw [← hb] at p2 q2 ⊢
  have p1' := lt_of_le_of_ne p1.2 q1
  have p2' := lt_of_le_of_ne p2.2 q2
  by_contra hc
  rcases le_abs.1 (not_lt.1 hc) with hc | hc
  · -- `a > 0 > b`, so `z.im > 0`, but the sine of `a - b` is not positive
    have ha0 : 0 < a := by linarith [p2.1]
    have h3 := Real.sin_pos_of_pos_of_lt_pi ha0 p1'
    have h4 : Real.sin (a - b) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [p2.1]) (by linarith)
    nlinarith [mul_pos r1 h3, mul_nonneg (mul_pos r1 r2).le (neg_nonneg.2 h4)]
  · have hb0 : 0 < b := by linarith [p1.1]
    have h3 := Real.sin_pos_of_pos_of_lt_pi hb0 p2'
    have h4 : 0 ≤ Real.sin (a - b) := by
      rw [← Real.sin_add_two_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [p1.1]) (by linarith)
    nlinarith [mul_pos r2 h3, mul_nonneg (mul_pos r1 r2).le h4]

/-- The cut plane of `arctan`: `1 + z²` is off `(-∞, 0]`. -/
theorem one_add_sq_mem_slitPlane_iff {z : ℂ} : 1 + z ^ 2 ∈ slitPlane ↔ z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1) := by
  have hre : (1 + z ^ 2).re = 1 + z.re ^ 2 - z.im ^ 2 := by simp [sq]; ring
  have him : (1 + z ^ 2).im = 2 * z.re * z.im := by simp [sq]; ring
  rw [mem_slitPlane_iff, hre, him]
  by_cases hx : z.re = 0
  · simp only [hx, mul_zero, zero_mul, ne_eq, not_true_eq_false, or_false, false_or]
    constructor
    · intro h; constructor <;> nlinarith
    · rintro ⟨h1, h2⟩; nlinarith
  · refine iff_of_true ?_ (.inl hx)
    by_cases hy : z.im = 0
    · left; rw [hy]; linarith [sq_nonneg z.re]
    · exact .inr (mul_ne_zero (mul_ne_zero two_ne_zero hx) hy)

theorem one_add_and_one_sub_mem_slitPlane {z : ℂ} (h : z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1)) :
    1 + I * z ∈ slitPlane ∧ 1 - I * z ∈ slitPlane := by
  simp only [mem_slitPlane_iff, add_re, sub_re, one_re, I_mul_re, add_im, sub_im, one_im, I_mul_im, zero_add, zero_sub, ne_eq, neg_eq_zero]
  rcases h with h | h
  · exact ⟨.inr h, .inr h⟩
  · exact ⟨.inl (by linarith), .inl (by linarith)⟩

namespace ComplexFunctions

theorem arctan_eq_logs (z : ℂ) : ComplexFunctions.arctan z = -I / 2 * (log (1 + I * z) - log (1 - I * z)) := by
  rw [ComplexFunctions.arctan, ComplexFunctions.arctanh]; ring

/-- `arctan` is odd everywhere. -/
theorem arctan_neg (z : ℂ) : ComplexFunctions.arctan (-z) = -ComplexFunctions.arctan z := by
  rw [arctan_eq_logs, arctan_eq_logs, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]; ring

theorem arctan_zero : ComplexFunctions.arctan 0 = 0 := by simp [arctan_eq_logs]

/-- Off the cuts the value is that of Mathlib's function. -/
theorem arctan_eq_of_re_ne_zero_or {z : ℂ} (h : z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1)) :
    ComplexFunctions.arctan z = Complex.arctan z := by
  obtain ⟨h1, h2⟩ := one_add_and_one_sub_mem_slitPlane h
  rw [arctan_eq_logs, Complex.arctan, mul_comm z I, log_div_of_abs_arg_sub_lt_pi (slitPlane_ne_zero h1) (slitPlane_ne_zero h2)
    (Complex.mem_slitPlane_iff_arg.1 h2).1 (abs_argument_one_add_sub_argument_one_sub_lt_pi h1 h2)]

/-- **Where `1 + z²` is off `(-∞, 0]`, the value is that of Mathlib's function.** -/
theorem arctan_eq {z : ℂ} (h : 1 + z ^ 2 ∈ slitPlane) : ComplexFunctions.arctan z = Complex.arctan z :=
  arctan_eq_of_re_ne_zero_or (one_add_sq_mem_slitPlane_iff.1 h)

/-- Off the cuts the two logarithms are one. -/
theorem arctan_eq_half_log {z : ℂ} (h : 1 + z ^ 2 ∈ slitPlane) :
    ComplexFunctions.arctan z = -I / 2 * log ((1 + z * I) / (1 - z * I)) := arctan_eq h

theorem arctan_eq_half_log_of_ratio_mem_slitPlane {z : ℂ} (h : (1 + z * I) / (1 - z * I) ∈ slitPlane) :
    ComplexFunctions.arctan z = -I / 2 * log ((1 + z * I) / (1 - z * I)) :=
  arctan_eq_of_re_ne_zero_or ((arctan_log_mem_slitPlane_iff z).1 h)

theorem re_arctan (z : ℂ) : (ComplexFunctions.arctan z).re = ((1 + I * z).arg - (1 - I * z).arg) / 2 := by
  rw [arctan_eq_logs, show ∀ w : ℂ, -I / 2 * w = -(I * w) / (2 : ℝ) from fun w => by push_cast; ring, Complex.div_ofReal_re,
    Complex.neg_re, Complex.I_mul_re, Complex.sub_im, Complex.log_im, Complex.log_im]
  ring

/-- The real part of the principal value is in `[-π/2, π/2]`. -/
theorem abs_re_arctan_le (z : ℂ) : |(ComplexFunctions.arctan z).re| ≤ Real.pi / 2 := by
  have hp := Real.pi_pos
  suffices h : |(1 + I * z).arg - (1 - I * z).arg| ≤ Real.pi by
    rw [re_arctan, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  by_cases h : z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1)
  · obtain ⟨h1, h2⟩ := one_add_and_one_sub_mem_slitPlane h
    exact (abs_argument_one_add_sub_argument_one_sub_lt_pi h1 h2).le
  · have hz : z = z.im * I := by apply Complex.ext <;> simp [not_not.1 (not_or.1 h).1]
    have real : ∀ r : ℝ, 0 ≤ (r : ℂ).arg ∧ (r : ℂ).arg ≤ Real.pi := fun r =>
      ⟨Complex.arg_nonneg_iff.2 (by simp), Complex.arg_le_pi _⟩
    have e1 : 1 + I * z = ((1 - z.im : ℝ) : ℂ) := by
      conv_lhs => rw [hz]
      push_cast; linear_combination (z.im : ℂ) * I_sq
    have e2 : 1 - I * z = ((1 + z.im : ℝ) : ℂ) := by
      conv_lhs => rw [hz]
      push_cast; linear_combination (-z.im : ℂ) * I_sq
    rw [e1, e2, abs_le]
    constructor <;> linarith [real (1 - z.im), real (1 + z.im), (real (1 - z.im)).1, (real (1 - z.im)).2, (real (1 + z.im)).1, (real (1 + z.im)).2]

private theorem log_ofReal_of_neg {s : ℝ} (hs : s < 0) : log (s : ℂ) = (Real.log s : ℂ) + Real.pi * I := by
  rw [Complex.log, Complex.arg_ofReal_of_neg hs, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]

private theorem ofReal_log_eq_of_pos {s : ℝ} (hs : 0 < s) : log (s : ℂ) = (Real.log s : ℂ) := (Complex.ofReal_log hs.le).symm

/-- On the upper cut the value is that of Mathlib's function. -/
theorem arctan_eq_on_upper_cut {y : ℝ} (h : 1 < y) : ComplexFunctions.arctan (y * I) = Complex.arctan (y * I) := by
  have e1 : 1 + I * (y * I) = ((1 - y : ℝ) : ℂ) := by push_cast; linear_combination (y : ℂ) * I_sq
  have e2 : 1 - I * (y * I) = ((1 + y : ℝ) : ℂ) := by push_cast; linear_combination (-y : ℂ) * I_sq
  rw [arctan_eq_logs, Complex.arctan, mul_comm (y * I : ℂ) I, e1, e2, ← ofReal_div, log_ofReal_of_neg (s := 1 - y) (by linarith),
    ofReal_log_eq_of_pos (s := 1 + y) (by linarith), log_ofReal_of_neg (div_neg_of_neg_of_pos (by linarith) (by linarith)),
    Real.log_div (by linarith) (by linarith)]
  push_cast; ring

/-- On the lower cut Mathlib's value is greater by `π`. -/
theorem arctan_eq_sub_pi_on_lower_cut {y : ℝ} (h : 1 < y) :
    ComplexFunctions.arctan (-(y * I)) = Complex.arctan (-(y * I)) - Real.pi := by
  have e1 : 1 + I * (-(y * I)) = ((1 + y : ℝ) : ℂ) := by push_cast; linear_combination (-y : ℂ) * I_sq
  have e2 : 1 - I * (-(y * I)) = ((1 - y : ℝ) : ℂ) := by push_cast; linear_combination (y : ℂ) * I_sq
  rw [arctan_eq_logs, Complex.arctan, mul_comm (-(y * I) : ℂ) I, e1, e2, ← ofReal_div, log_ofReal_of_neg (s := 1 - y) (by linarith),
    ofReal_log_eq_of_pos (s := 1 + y) (by linarith), log_ofReal_of_neg (div_neg_of_pos_of_neg (by linarith) (by linarith)),
    Real.log_div (by linarith) (by linarith)]
  push_cast; linear_combination (Real.pi : ℂ) * I_sq

/-- Except at `± i`, the value is Mathlib's, or Mathlib's minus `π`. -/
theorem arctan_eq_or_eq_sub_pi {z : ℂ} (h1 : z ≠ I) (h2 : z ≠ -I) :
    ComplexFunctions.arctan z = Complex.arctan z ∨ ComplexFunctions.arctan z = Complex.arctan z - Real.pi := by
  by_cases h : z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1)
  · exact .inl (arctan_eq_of_re_ne_zero_or h)
  · simp only [not_or, not_not, not_and, not_lt] at h
    obtain ⟨hr, hi⟩ := h
    have hz : z = z.im * I := by apply Complex.ext <;> simp [hr]
    rcases lt_or_ge (-1) z.im with h3 | h3
    · have h4 : 1 < z.im := lt_of_le_of_ne (hi h3) fun h4 => h1 (by rw [hz, ← h4]; simp)
      left; rw [hz]; exact arctan_eq_on_upper_cut h4
    · have h4 : 1 < -z.im := by
        have h5 : z.im ≠ -1 := fun h5 => h2 (by rw [hz, h5]; simp)
        linarith [lt_of_le_of_ne h3 h5]
      right
      have h5 := arctan_eq_sub_pi_on_lower_cut h4
      rwa [show -(((-z.im : ℝ) : ℂ) * I) = z by conv_rhs => rw [hz]
                                                push_cast; ring] at h5

theorem tan_arctan {z : ℂ} (h1 : z ≠ I) (h2 : z ≠ -I) : Complex.tan (ComplexFunctions.arctan z) = z := by
  rcases arctan_eq_or_eq_sub_pi h1 h2 with h | h
  · rw [h, Complex.tan_arctan h1 h2]
  · rw [h, Complex.tan_sub_pi, Complex.tan_arctan h1 h2]

/-- The function extends the real one. -/
theorem ofReal_arctan (x : ℝ) : (Real.arctan x : ℂ) = ComplexFunctions.arctan x := by
  rw [Complex.ofReal_arctan, arctan_eq_of_re_ne_zero_or (.inr (by simp))]

/-- `arctan (-2 i)` has the real part `-π / 2`, and `arctan (2 i)` the real part `π / 2`. -/
theorem arctan_neg_two_mul_I : ComplexFunctions.arctan (-(2 * I)) = -(Real.pi / 2) - Real.log 3 / 2 * I := by
  have e1 : 1 + I * (-(2 * I)) = ((3 : ℝ) : ℂ) := by push_cast; linear_combination (-2 : ℂ) * I_sq
  have e2 : 1 - I * (-(2 * I)) = ((-1 : ℝ) : ℂ) := by push_cast; linear_combination (2 : ℂ) * I_sq
  rw [arctan_eq_logs, e1, e2, log_ofReal_of_neg (s := -1) (by norm_num), ofReal_log_eq_of_pos (s := 3) (by norm_num)]
  simp only [Real.log_neg_eq_log, Real.log_one, ofReal_zero]
  linear_combination (Real.pi / 2 : ℂ) * I_sq

end ComplexFunctions

/-- The derivative of the principal arctangent off its cuts. -/
theorem hasStrictDerivAt_complex_arctan {z : ℂ} (hz : z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1)) :
    HasStrictDerivAt ComplexFunctions.arctan (1 / (1 + z ^ 2)) z := by
  obtain ⟨hp, hm⟩ := one_add_and_one_sub_mem_slitPlane hz
  have h1 : HasStrictDerivAt (fun w : ℂ => 1 + I * w) I z := by
    simpa using ((hasStrictDerivAt_id z).const_mul I).const_add 1
  have h2 : HasStrictDerivAt (fun w : ℂ => 1 - I * w) (-I) z := by
    simpa using ((hasStrictDerivAt_id z).const_mul I).const_sub 1
  have h := ((h1.clog hp).sub (h2.clog hm)).const_mul (-I / 2)
  rw [show ComplexFunctions.arctan = fun w => -I / 2 * (log (1 + I * w) - log (1 - I * w)) from
    funext ComplexFunctions.arctan_eq_logs]
  convert h using 1
  have p := slitPlane_ne_zero hp
  have m := slitPlane_ne_zero hm
  have e : 1 + z ^ 2 = (1 + I * z) * (1 - I * z) := by linear_combination (z ^ 2) * I_sq
  rw [e, one_div, mul_inv, div_eq_mul_inv I, div_eq_mul_inv (-I)]
  linear_combination ((1 / 2 : ℂ) * ((1 + I * z)⁻¹ + (1 - I * z)⁻¹)) * I_sq +
    (1 / 2 : ℂ) * ((1 - I * z)⁻¹ * mul_inv_cancel₀ p + (1 + I * z)⁻¹ * mul_inv_cancel₀ m)

end OSR
