module

public import OSR.Interp
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # A branch-preserving split of a square root nested over a quartic -/

namespace OSR.Toolkit

private theorem slit_of_pos_real_sum {u v : ℂ} (hr : 0 < (u + v).re) (hi : (u + v).im = 0)
    (h : u * v ∈ Complex.slitPlane) : u ∈ Complex.slitPlane := by
  by_contra hu
  simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hu
  have vi : v.im = 0 := by simpa [Complex.add_im, hu.2] using hi
  have vr : 0 < v.re := by simp only [Complex.add_re] at hr; linarith [hu.1]
  rw [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, hu.2, vi] at h
  simp [not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hu.1 vr.le)] at h

private theorem positive_re_rotated_sum {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re)
    (hr : 0 < (u ^ 2 + v ^ 2).re) (hi : (u ^ 2 + v ^ 2).im = 0) :
    0 < (((1 - Complex.I) * v + (1 + Complex.I) * u) / 2).re := by
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at hr hi
  have he : u.re * u.im = -(v.re * v.im) := by linarith
  have eq : (u.re ^ 2 + v.re ^ 2) * (v.re ^ 2 - u.im ^ 2) =
      v.re ^ 2 * (u.re ^ 2 + v.re ^ 2 - u.im ^ 2 - v.im ^ 2) := by
    have hh := congrArg (· ^ 2) he
    linear_combination -hh
  have hp : 0 < v.re ^ 2 - u.im ^ 2 := by
    apply pos_of_mul_pos_left _ (by positivity : 0 ≤ u.re ^ 2 + v.re ^ 2)
    rw [mul_comm, eq]
    exact mul_pos (pow_pos hv _) (by nlinarith)
  have hi' : u.im < v.re := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.2 hh) (show 0 ≤ u.im + v.re by linarith)]
  have hh : 0 < (v.re + u.re) * (v.re - u.im) := mul_pos (by positivity) (sub_pos.2 hi')
  have hs : 0 < v.re * (v.re + u.re + v.im - u.im) := by
    nlinarith only [he, hh]
  have hs' := pos_of_mul_pos_right hs hv.le
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, add_zero, sub_zero, zero_add,
    zero_sub, one_mul, neg_mul]
  linarith

/-- When `r > 0`, the two shifted roots in the splitting formula need no cuts
beyond that of the original inner square root. -/
theorem nested_quartic_root_split {r : ℝ} (hr : 0 < r) {w : ℂ}
    (h : (r : ℂ) ^ 2 + w ^ 2 ∈ Complex.slitPlane) :
    let a := (r : ℂ) - Complex.I * w
    let b := (r : ℂ) + Complex.I * w
    a ∈ Complex.slitPlane ∧ b ∈ Complex.slitPlane ∧
      ComplexFunctions.sqrt (w + ComplexFunctions.sqrt ((r : ℂ) ^ 2 + w ^ 2)) /
        ComplexFunctions.sqrt ((r : ℂ) ^ 2 + w ^ 2) =
      (1 - Complex.I) / 2 * (ComplexFunctions.sqrt a)⁻¹ + (1 + Complex.I) / 2 * (ComplexFunctions.sqrt b)⁻¹ := by
  let a := (r : ℂ) - Complex.I * w
  let b := (r : ℂ) + Complex.I * w
  have hab : a + b = (2 * r : ℝ) := by push_cast; dsimp [a, b]; ring
  have hab' : a * b = (r : ℂ) ^ 2 + w ^ 2 := by
    dsimp [a, b]
    linear_combination -w ^ 2 * Complex.I_sq
  have ha := slit_of_pos_real_sum (u := a) (v := b) (by rw [hab]; simp [hr]) (by rw [hab]; simp) (hab' ▸ h)
  have hb := slit_of_pos_real_sum (u := b) (v := a) (by rw [add_comm, hab]; simp [hr]) (by rw [add_comm, hab]; simp)
    (by rwa [mul_comm, hab'])
  let u := ComplexFunctions.sqrt a
  let v := ComplexFunctions.sqrt b
  have hu : u ^ 2 = a := by simp [u, v, ComplexFunctions.sqrt]
  have hv : v ^ 2 = b := by simp [u, v, ComplexFunctions.sqrt]
  have hup := re_sqrt_pos_of_mem_slitPlane ha
  have hvp := re_sqrt_pos_of_mem_slitPlane hb
  have hi : (u ^ 2 + v ^ 2).im = 0 := by rw [hu, hv, hab]; simp
  have hp : 0 < (u ^ 2 + v ^ 2).re := by rw [hu, hv, hab]; simp [hr]
  have huv : 0 < (u * v).re := by
    simp only [pow_two, Complex.add_im, Complex.mul_im] at hi
    rw [Complex.mul_re]
    have eq : u.im = -(v.re * v.im) / u.re := by apply (eq_div_iff (ne_of_gt hup)).2; linarith
    rw [eq, show u.re * v.re - -(v.re * v.im) / u.re * v.im =
      u.re * v.re + v.re * v.im ^ 2 / u.re by ring]
    exact add_pos_of_pos_of_nonneg (mul_pos hup hvp) (div_nonneg (mul_nonneg hvp.le (sq_nonneg _)) hup.le)
  have hR : ComplexFunctions.sqrt ((r : ℂ) ^ 2 + w ^ 2) = u * v :=
    complex_functions_sqrt_eq_of_sq_eq huv (by rw [mul_pow, hu, hv, hab'])
  let s := ((1 - Complex.I) * v + (1 + Complex.I) * u) / 2
  have hs : s ^ 2 = w + u * v := by
    dsimp [s]
    have hc := Complex.I_sq
    have habDiff : b - a = 2 * Complex.I * w := by dsimp [a, b]; ring
    linear_combination ((2 * Complex.I) / 4) * hu - ((2 * Complex.I) / 4) * hv -
      (Complex.I / 2) * habDiff + ((u - v) ^ 2 / 4 - w) * hc
  have hS := complex_functions_sqrt_eq_of_sq_eq (positive_re_rotated_sum hup hvp hp hi) hs
  refine ⟨ha, hb, ?_⟩
  change _ = (1 - Complex.I) / 2 * u⁻¹ + (1 + Complex.I) / 2 * v⁻¹
  rw [hR, hS]
  have un : u ≠ 0 := fun e => by have hh := congrArg Complex.re e; simp at hh; linarith
  have vn : v ≠ 0 := fun e => by have hh := congrArg Complex.re e; simp at hh; linarith
  field_simp
  rfl

end OSR.Toolkit
