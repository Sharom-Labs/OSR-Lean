module

public import OSR.ComplexArctan
import OSR.Semantics
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticRoot

@[expose] public section

/-!
# The inverse functions and the square root over ℂ: the properties of the dictionaries

Obligations of the registry (`OSR/Semantics.lean`) for `transc1#arcsin`, `arccos`, `arcsinh`,
`arccosh`, `arctanh`, `arctan`, and `arith1#root` over ℂ: the CMPs of the content dictionary off the
branch cuts, and the agreement with the real functions.  No rule imports this module, so a change
here checks no rule again.
-/

namespace OSR.MappingEvidence

open Complex OSR

/-! ### Square root -/

/-- On the nonnegative reals the principal square root is the real one. -/
theorem sqrt_ofReal {x : ℝ} (h : 0 ≤ x) : ComplexFunctions.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [ComplexFunctions.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow h]
  norm_num

theorem sqrt_sq (z : ℂ) : ComplexFunctions.sqrt z ^ 2 = z := Registry.complex_sqrt_sq z

theorem argument_mem_half_pi_range_of_re_pos {w : ℂ} (hw : 0 < w.re) : -(Real.pi / 2) < w.arg ∧ w.arg < Real.pi / 2 :=
  abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))

theorem sqrt_eq_of_sq {w z : ℂ} (hw : 0 < w.re) (h : w ^ 2 = z) : ComplexFunctions.sqrt z = w := by
  have h0 : w ≠ 0 := fun h0 => by simp [h0] at hw
  have h1 := sqrt_sq z
  rw [← h] at h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · rw [← h, h2]
  · have h3 : z ∈ slitPlane := by
      rw [← h, Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, pow_ne_zero 2 h0⟩
      have ha := argument_mem_half_pi_range_of_re_pos hw
      rw [sq, Complex.arg_mul h0 h0 ⟨by linarith, by linarith⟩]
      linarith
    have h4 := Toolkit.re_sqrt_pos_of_mem_slitPlane h3
    rw [← h, h2, Complex.neg_re] at h4
    linarith

/-! ### `arcsin` and `arccos` -/

theorem arcsin_eq_log (z : ℂ) : ComplexFunctions.arcsin z = -I * log (ComplexFunctions.sqrt (1 - z ^ 2) + I * z) := by
  rw [ComplexFunctions.arcsin, add_comm]

/-- The complex function extends the real one. -/
theorem arcsin_ofReal {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    ComplexFunctions.arcsin (x : ℂ) = (Real.arcsin x : ℂ) := by
  have hs : (1 : ℂ) - (x : ℂ) ^ 2 = ((1 - x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hc : ComplexFunctions.sqrt (1 - (x : ℂ) ^ 2) = Complex.cos (Real.arcsin x : ℝ) := by
    rw [hs, sqrt_ofReal (by nlinarith), ← Real.cos_arcsin, Complex.ofReal_cos]
  have hx : Complex.sin (Real.arcsin x : ℝ) = (x : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_arcsin h1 h2]
  have hp := Real.pi_pos
  have h3 := Real.neg_pi_div_two_le_arcsin x
  have h4 := Real.arcsin_le_pi_div_two x
  have he : I * (x : ℂ) + ComplexFunctions.sqrt (1 - (x : ℂ) ^ 2) = exp ((Real.arcsin x : ℝ) * I) := by
    rw [hc, Complex.exp_mul_I, hx]; ring
  rw [ComplexFunctions.arcsin, he, Complex.log_exp (by simp; linarith) (by simp; linarith)]
  linear_combination (-(Real.arcsin x : ℂ)) * I_sq

theorem arcsin_sin_ofReal {x : ℝ} (h1 : -(Real.pi / 2) ≤ x) (h2 : x ≤ Real.pi / 2) :
    ComplexFunctions.arcsin (Complex.sin x) = x := by
  rw [← Complex.ofReal_sin, arcsin_ofReal (Real.neg_one_le_sin x) (Real.sin_le_one x),
    Real.arcsin_sin h1 h2]

/-- The complex function extends the real one. -/
theorem arccos_ofReal {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    ComplexFunctions.arccos (x : ℂ) = (Real.arccos x : ℂ) := by
  rw [ComplexFunctions.arccos, arcsin_ofReal h1 h2, Real.arccos]; push_cast; ring

theorem arccos_cos_ofReal {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ Real.pi) :
    ComplexFunctions.arccos (Complex.cos x) = x := by
  rw [← Complex.ofReal_cos, arccos_ofReal (Real.neg_one_le_cos x) (Real.cos_le_one x),
    Real.arccos_cos h1 h2]

theorem arcsin_log_argument_mul_conjugate_eq_one (z : ℂ) :
    (I * z + ComplexFunctions.sqrt (1 - z ^ 2)) * (ComplexFunctions.sqrt (1 - z ^ 2) - I * z) = 1 := by
  linear_combination sqrt_sq (1 - z ^ 2) - z ^ 2 * I_sq

/-- Off the cuts, `i z + √(1 - z²)` has a positive real part. -/
theorem re_arcsin_log_argument_pos {z : ℂ} (h : 1 - z ^ 2 ∈ slitPlane) :
    0 < (I * z + ComplexFunctions.sqrt (1 - z ^ 2)).re := by
  have h1 := Toolkit.abs_arcsin_re_lt_pi_div_two h
  have hr : (ComplexFunctions.arcsin z).re = arg (I * z + ComplexFunctions.sqrt (1 - z ^ 2)) := by
    rw [ComplexFunctions.arcsin, ← Complex.log_im, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  rw [hr, Complex.abs_arg_lt_pi_div_two_iff] at h1
  exact h1.resolve_right (left_ne_zero_of_mul_eq_one (arcsin_log_argument_mul_conjugate_eq_one z))

theorem arccos_eq_log {z : ℂ} (h : 1 - z ^ 2 ∈ slitPlane) :
    ComplexFunctions.arccos z = -I * log (z + I * ComplexFunctions.sqrt (1 - z ^ 2)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = I * z + ComplexFunctions.sqrt (1 - z ^ 2) := ⟨_, rfl⟩
  have hp : 0 < w.re := hw ▸ re_arcsin_log_argument_pos h
  have h0 : w ≠ 0 := fun h0 => by simp [h0] at hp
  have ha := argument_mem_half_pi_range_of_re_pos hp
  have hpi := Real.pi_pos
  have hinv : ComplexFunctions.sqrt (1 - z ^ 2) - I * z = w⁻¹ :=
    eq_inv_of_mul_eq_one_right (hw ▸ arcsin_log_argument_mul_conjugate_eq_one z)
  have hm : z + I * ComplexFunctions.sqrt (1 - z ^ 2) = I * w⁻¹ := by
    rw [← hinv]; linear_combination z * I_sq
  have hl : log (I * w⁻¹) = log I + log w⁻¹ := by
    refine (Complex.log_mul_eq_add_log_iff I_ne_zero (inv_ne_zero h0)).2 ?_
    rw [Complex.arg_I, Complex.arg_inv, ite_eq_right (by linarith)]
    constructor <;> linarith
  rw [hm, hl, Complex.log_inv _ (by linarith), Complex.log_I, ComplexFunctions.arccos, ComplexFunctions.arcsin, ← hw]
  linear_combination ((Real.pi : ℂ) / 2) * I_sq

/-! ### `arcsinh` -/

theorem arcsinh_eq_log (z : ℂ) : ComplexFunctions.arcsinh z = log (z + ComplexFunctions.sqrt (1 + z ^ 2)) := by
  rw [ComplexFunctions.arcsinh, add_comm (z ^ 2)]

/-- The complex function extends the real one. -/
theorem arcsinh_ofReal (x : ℝ) : ComplexFunctions.arcsinh (x : ℂ) = (Real.arsinh x : ℂ) := by
  have h1 : (x : ℂ) ^ 2 + 1 = ((1 + x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : 0 ≤ x + √(1 + x ^ 2) := by
    have := Real.abs_le_sqrt (show x ^ 2 ≤ 1 + x ^ 2 by linarith)
    linarith [neg_abs_le x]
  rw [ComplexFunctions.arcsinh, h1, sqrt_ofReal (by positivity), Real.arsinh, Complex.ofReal_log h2]
  push_cast; rfl

theorem arcsinh_eq_arcsin_I_mul {z : ℂ} (h : z ^ 2 + 1 ∈ slitPlane) :
    ComplexFunctions.arcsinh z = -I * ComplexFunctions.arcsin (I * z) := by
  have e : 1 - (I * z) ^ 2 = z ^ 2 + 1 := by linear_combination (-z ^ 2) * I_sq
  have hp := re_arcsin_log_argument_pos (z := I * z) (e ▸ h)
  have ha := argument_mem_half_pi_range_of_re_pos hp
  have hinv := eq_inv_of_mul_eq_one_right (arcsin_log_argument_mul_conjugate_eq_one (I * z))
  have hm : z + ComplexFunctions.sqrt (z ^ 2 + 1) = (I * (I * z) + ComplexFunctions.sqrt (1 - (I * z) ^ 2))⁻¹ := by
    rw [← hinv, e]; linear_combination z * I_sq
  rw [ComplexFunctions.arcsinh, hm, Complex.log_inv _ (by linarith [Real.pi_pos]), ComplexFunctions.arcsin]
  linear_combination (-log (I * (I * z) + ComplexFunctions.sqrt (1 - (I * z) ^ 2))) * I_sq

/-! ### `arctanh` -/

/-- Off the cuts the two logarithms of the definition are one (DLMF 4.37.24). -/
theorem arctanh_eq_half_log_div {z : ℂ} (h1 : 1 + z ∈ slitPlane) (h2 : 1 - z ∈ slitPlane) :
    ComplexFunctions.arctanh z = 1 / 2 * log ((1 + z) / (1 - z)) := by
  rw [log_div_of_abs_arg_sub_lt_pi (slitPlane_ne_zero h1) (slitPlane_ne_zero h2)
    (Complex.mem_slitPlane_iff_arg.1 h2).1 (abs_argument_one_add_sub_argument_one_sub_lt_pi h1 h2), ComplexFunctions.arctanh]
  ring

theorem arctanh_ofReal_eq_half_log_div {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    ComplexFunctions.arctanh (x : ℂ) = 1 / 2 * log ((1 + x) / (1 - x)) :=
  arctanh_eq_half_log_div (.inl (by simp; linarith)) (.inl (by simp; linarith))

/-- The complex function extends the real one. -/
theorem arctanh_ofReal {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    ComplexFunctions.arctanh (x : ℂ) = (Real.artanh x : ℂ) := by
  have h : (0 : ℝ) ≤ (1 + x) / (1 - x) := div_nonneg (by linarith) (by linarith)
  rw [arctanh_ofReal_eq_half_log_div h1 h2, Real.artanh_eq_half_log (Set.mem_Icc.2 ⟨h1.le, h2.le⟩)]
  push_cast [Complex.ofReal_log h]
  rfl

/-- CMP 2 holds everywhere. -/
theorem arctanh_eq_arctan_I_mul (z : ℂ) : ComplexFunctions.arctanh z = -I * ComplexFunctions.arctan (I * z) := by
  rw [ComplexFunctions.arctan, show I * (I * z) = -z by linear_combination z * I_sq, ComplexFunctions.arctanh,
    ComplexFunctions.arctanh, sub_neg_eq_add, ← sub_eq_add_neg]
  linear_combination (-(1 / 2) * (log (1 - z) - log (1 + z))) * I_sq

/-! ### `arccosh` -/

theorem arccosh_eq_two_mul_log {z : ℂ} (h : z - 1 ∈ slitPlane) :
    ComplexFunctions.arccosh z = 2 * log (ComplexFunctions.sqrt ((z + 1) / 2) + ComplexFunctions.sqrt ((z - 1) / 2)) := by
  have hz : z + 1 ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff] at h ⊢
    simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero] at h ⊢
    exact h.imp_left fun h => by linarith
  have half : ∀ w : ℂ, w ∈ slitPlane → w / 2 ∈ slitPlane := fun w hw => by
    rw [Complex.mem_slitPlane_iff] at hw ⊢
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im]
    exact hw.imp (fun h => by linarith) fun h => by simpa using h
  obtain ⟨a, ha⟩ : ∃ a, a = ComplexFunctions.sqrt ((z + 1) / 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ComplexFunctions.sqrt ((z - 1) / 2) := ⟨_, rfl⟩
  have a1 : 0 < a.re := ha ▸ Toolkit.re_sqrt_pos_of_mem_slitPlane (half _ hz)
  have b1 : 0 < b.re := hb ▸ Toolkit.re_sqrt_pos_of_mem_slitPlane (half _ h)
  have a2 : a ^ 2 = (z + 1) / 2 := ha ▸ sqrt_sq _
  have b2 : b ^ 2 = (z - 1) / 2 := hb ▸ sqrt_sq _
  have r2 : (0 : ℝ) < √2 := by positivity
  have s2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have p1 : ComplexFunctions.sqrt (z + 1) = (√2 : ℝ) * a :=
    sqrt_eq_of_sq (by rw [Complex.re_ofReal_mul]; positivity) (by rw [mul_pow, s2, a2]; ring)
  have p2 : ComplexFunctions.sqrt (z - 1) = (√2 : ℝ) * b :=
    sqrt_eq_of_sq (by rw [Complex.re_ofReal_mul]; positivity) (by rw [mul_pow, s2, b2]; ring)
  have hs : z + ComplexFunctions.sqrt (z - 1) * ComplexFunctions.sqrt (z + 1) = (a + b) * (a + b) := by
    rw [p1, p2]; linear_combination a * b * s2 - a2 - b2
  have hr : 0 < (a + b).re := by simpa using add_pos a1 b1
  have h0 : a + b ≠ 0 := fun h0 => by simp [h0] at hr
  have har := argument_mem_half_pi_range_of_re_pos hr
  rw [ComplexFunctions.arccosh, ← ha, ← hb, hs,
    (Complex.log_mul_eq_add_log_iff h0 h0).2 ⟨by linarith, by linarith⟩]
  ring

/-- CMP 2 of `transc1#arccosh`, `arccosh z = i (π - arccos z)`, contradicts CMP 1: with
`cosh (arccosh z) = z` and `cos (arccos z) = z` it gives `z = -z`.  So it holds at no `z ≠ 0`. -/
theorem arccosh_ne_I_mul_pi_sub_arccos {z a c : ℂ} (h0 : z ≠ 0) (ha : Complex.cosh a = z)
    (hc : Complex.cos c = z) : a ≠ I * (Real.pi - c) := fun h => by
  have h1 : Complex.cosh (I * (Real.pi - c)) = -z := by
    rw [mul_comm, Complex.cosh_mul_I, Complex.cos_pi_sub, hc]
  rw [h, h1] at ha
  exact h0 (by linear_combination (-1 / 2 : ℂ) * ha)

/-! ### `arctan` -/

/-- Off the cuts the value is that of CMP 1. -/
theorem arctan_eq_log_div {z : ℂ} (h : 1 + z ^ 2 ∈ slitPlane) :
    ComplexFunctions.arctan z = I / 2 * log ((1 - I * z) / (1 + I * z)) := by
  obtain ⟨h1, h2⟩ := one_add_and_one_sub_mem_slitPlane (one_add_sq_mem_slitPlane_iff.1 h)
  rw [log_div_of_abs_arg_sub_lt_pi (slitPlane_ne_zero h2) (slitPlane_ne_zero h1) (Complex.mem_slitPlane_iff_arg.1 h1).1
    (by rw [abs_sub_comm]; exact abs_argument_one_add_sub_argument_one_sub_lt_pi h1 h2), ComplexFunctions.arctan_eq_logs]
  ring

/-- On the upper cut, `z = i y` with `y > 1`, the value of CMP 1 is the principal value minus `π`. -/
theorem arctan_log_formula_eq_sub_pi_on_upper_cut {y : ℝ} (h : 1 < y) :
    I / 2 * log ((1 - I * (y * I)) / (1 + I * (y * I))) = ComplexFunctions.arctan (y * I) - Real.pi := by
  have e1 : 1 + I * (y * I) = ((1 - y : ℝ) : ℂ) := by push_cast; linear_combination (y : ℂ) * I_sq
  have e2 : 1 - I * (y * I) = ((1 + y : ℝ) : ℂ) := by push_cast; linear_combination (-y : ℂ) * I_sq
  have l : ∀ s : ℝ, s < 0 → log (s : ℂ) = (Real.log s : ℂ) + Real.pi * I := fun s hs => by
    rw [Complex.log, Complex.arg_ofReal_of_neg hs, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  rw [ComplexFunctions.arctan_eq_logs, e1, e2, ← Complex.ofReal_div, l _ (div_neg_of_pos_of_neg (by linarith) (by linarith)),
    l (1 - y) (by linarith), ← Complex.ofReal_log (x := 1 + y) (by linarith), Real.log_div (by linarith) (by linarith)]
  push_cast
  linear_combination (Real.pi : ℂ) * I_sq

/-- On the lower cut, `z = -i y` with `y > 1`, the value of CMP 1 is the principal value. -/
theorem arctan_eq_log_div_on_lower_cut {y : ℝ} (h : 1 < y) :
    ComplexFunctions.arctan (-(y * I)) = I / 2 * log ((1 - I * (-(y * I))) / (1 + I * (-(y * I)))) := by
  have e1 : 1 + I * (-(y * I)) = ((1 + y : ℝ) : ℂ) := by push_cast; linear_combination (-y : ℂ) * I_sq
  have e2 : 1 - I * (-(y * I)) = ((1 - y : ℝ) : ℂ) := by push_cast; linear_combination (y : ℂ) * I_sq
  have l : ∀ s : ℝ, s < 0 → log (s : ℂ) = (Real.log s : ℂ) + Real.pi * I := fun s hs => by
    rw [Complex.log, Complex.arg_ofReal_of_neg hs, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  rw [ComplexFunctions.arctan_eq_logs, e1, e2, ← Complex.ofReal_div, l _ (div_neg_of_neg_of_pos (by linarith) (by linarith)),
    l (1 - y) (by linarith), ← Complex.ofReal_log (x := 1 + y) (by linarith), Real.log_div (by linarith) (by linarith)]
  push_cast
  ring

theorem arctan_tan_ofReal {x : ℝ} (h1 : -(Real.pi / 2) < x) (h2 : x < Real.pi / 2) :
    ComplexFunctions.arctan (Complex.tan x) = x := by
  rw [← Complex.ofReal_tan, ← ComplexFunctions.ofReal_arctan, Real.arctan_tan h1 h2]

end OSR.MappingEvidence
