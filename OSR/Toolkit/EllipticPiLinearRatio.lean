module

public import OSR.Heads.EllipticPi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OSR.Toolkit.EllipticReal

/-!
# `√(d + e x)/(√(f + g x) √(a + b x + c x²))` over ℝ

With `q² = b² - 4 a c` the antiderivative is an elliptic integral of the third kind with the amplitude
`arcsin (√(2 c d - e (b + q)) √(f + g x)/(√(2 c f - g (b + q)) √(d + e x)))`, times a constant. The signs of four coefficients keep the sine
between 0 and 1 wherever the integrand has a value.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR.Heads Filter Topology

variable {a b c d e f g q t : ℝ}

/-- Where the integrand has a value, both linear factors of the quadratic have the right sign. -/
theorem linear_factor_signs (hq : q ^ 2 = b ^ 2 - 4 * a * c) (q0 : 0 ≤ q) (hX2 : 0 < 2 * c * d - e * (b + q)) (hX1 : 2 * c * d - e * (b - q) < 0)
    (hY1 : 0 < c * (2 * c * f - g * (b - q))) (hE : c * (e * f - d * g) < 0)
    (hP : 0 < d + e * t) (hR : 0 < f + g * t) (hQ : 0 < a + b * t + c * t ^ 2) :
    0 < (e * f - d * g) * (2 * c * t + b + q) ∧ 0 < (2 * c * f - g * (b - q)) * ((e * f - d * g) * (2 * c * t + b - q)) := by
  have c0 : c ≠ 0 := left_ne_zero_of_mul hY1.ne'
  have hq1 : 0 < q := lt_of_le_of_ne q0 fun h => by rw [← h] at hX1 hX2; simp only [add_zero, sub_zero] at hX1 hX2; linarith
  have h4 : 4 * c * (a + b * t + c * t ^ 2) = (2 * c * t + b - q) * (2 * c * t + b + q) := by linear_combination hq
  have h1 : (2 * c * f - g * (b - q)) * (d + e * t) - (2 * c * d - e * (b - q)) * (f + g * t) = (e * f - d * g) * (2 * c * t + b - q) := by ring
  rcases lt_or_gt_of_ne c0 with hc | hc
  · have hE' : 0 < e * f - d * g := pos_of_mul_neg_right hE hc.le
    have hY : 2 * c * f - g * (b - q) < 0 := by by_contra h; exact absurd hY1 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hc.le (not_lt.1 h)))
    have h5 : (2 * c * t + b - q) * (2 * c * t + b + q) < 0 := by rw [← h4]; exact mul_neg_of_neg_of_pos (by linarith) hQ
    have h6 : 2 * c * t + b - q < 0 := by by_contra h; exact absurd h5 (not_lt.2 (mul_nonneg (not_lt.1 h) (by linarith [not_lt.1 h])))
    exact ⟨mul_pos hE' (pos_of_mul_neg_right h5 h6.le), mul_pos_of_neg_of_neg hY (mul_neg_of_pos_of_neg hE' h6)⟩
  · have hE' : e * f - d * g < 0 := neg_of_mul_neg_right hE hc.le
    have hY : 0 < 2 * c * f - g * (b - q) := (pos_iff_pos_of_mul_pos hY1).1 hc
    have h5 : 0 < (2 * c * t + b - q) * (2 * c * t + b + q) := by rw [← h4]; positivity
    have h6 : 0 < (e * f - d * g) * (2 * c * t + b - q) := by rw [← h1]; nlinarith [mul_pos hY hP, mul_pos (neg_pos.2 hX1) hR]
    have h7 : 2 * c * t + b - q < 0 := by by_contra h; exact absurd h6 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hE'.le (not_lt.1 h)))
    have h8 : 2 * c * t + b + q < 0 := by by_contra h; exact absurd h5 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h7.le (not_lt.1 h)))
    exact ⟨mul_pos_of_neg_of_neg hE' h8, mul_pos hY h6⟩

/-- The antiderivative, with the domain of the elliptic integral. -/
theorem hasDerivAt_ellipticPi_arcsin_linear_ratio (hq : q ^ 2 = b ^ 2 - 4 * a * c) (q0 : 0 ≤ q) (g0 : g ≠ 0)
    (hX2 : 0 < 2 * c * d - e * (b + q)) (hY2 : 0 < 2 * c * f - g * (b + q)) (hX1 : 2 * c * d - e * (b - q) < 0)
    (hY1 : 0 < c * (2 * c * f - g * (b - q))) (hE : c * (e * f - d * g) < 0)
    (hP : 0 < d + e * t) (hR : 0 < f + g * t) (hQ : 0 < a + b * t + c * t ^ 2) :
    RealEllipticPiDomain (e * (2 * c * f - g * (b + q)) / (g * (2 * c * d - e * (b + q))))
      (Real.arcsin (√(2 * c * d - e * (b + q)) * √(f + g * t) / (√(2 * c * f - g * (b + q)) * √(d + e * t))))
      ((2 * c * d - e * (b - q)) * (2 * c * f - g * (b + q)) / ((2 * c * f - g * (b - q)) * (2 * c * d - e * (b + q)))) ∧
    HasDerivAt (fun v => -4 * c * (e * f - d * g) / (g * √(c * (2 * c * d - e * (b + q)) * (2 * c * f - g * (b - q)))) *
      realEllipticPi (e * (2 * c * f - g * (b + q)) / (g * (2 * c * d - e * (b + q))))
        (Real.arcsin (√(2 * c * d - e * (b + q)) * √(f + g * v) / (√(2 * c * f - g * (b + q)) * √(d + e * v))))
        ((2 * c * d - e * (b - q)) * (2 * c * f - g * (b + q)) / ((2 * c * f - g * (b - q)) * (2 * c * d - e * (b + q)))))
      (√(d + e * t) * (√(f + g * t) * √(a + b * t + c * t ^ 2))⁻¹) t ∧
    √(2 * c * d - e * (b + q)) * √(f + g * t) / (√(2 * c * f - g * (b + q)) * √(d + e * t)) ≤ 1 := by
  obtain ⟨s2, s1⟩ := linear_factor_signs hq q0 hX2 hX1 hY1 hE hP hR hQ
  have c0 : c ≠ 0 := left_ne_zero_of_mul hY1.ne'
  have E0 : e * f - d * g ≠ 0 := right_ne_zero_of_mul hE.ne
  have Y0 : 2 * c * f - g * (b - q) ≠ 0 := right_ne_zero_of_mul hY1.ne'
  have i1 : (2 * c * f - g * (b - q)) * (d + e * t) - (2 * c * d - e * (b - q)) * (f + g * t) = (e * f - d * g) * (2 * c * t + b - q) := by ring
  have i2 : (2 * c * f - g * (b + q)) * (d + e * t) - (2 * c * d - e * (b + q)) * (f + g * t) = (e * f - d * g) * (2 * c * t + b + q) := by ring
  have i3 : g * (d + e * t) - e * (f + g * t) = -(e * f - d * g) := by ring
  have h4 : 4 * c * (a + b * t + c * t ^ 2) = (2 * c * t + b - q) * (2 * c * t + b + q) := by linear_combination hq
  have dP : HasDerivAt (fun v => √(d + e * v)) (e / (2 * √(d + e * t))) t :=
    (((hasDerivAt_id' t).const_mul e).const_add d |>.sqrt hP.ne').congr_deriv (by simp)
  have dR : HasDerivAt (fun v => √(f + g * v)) (g / (2 * √(f + g * t))) t :=
    (((hasDerivAt_id' t).const_mul g).const_add f |>.sqrt hR.ne').congr_deriv (by simp)
  generalize 2 * c * d - e * (b + q) = X2 at *
  generalize 2 * c * f - g * (b + q) = Y2 at *
  generalize 2 * c * d - e * (b - q) = X1 at *
  generalize 2 * c * f - g * (b - q) = Y1 at *
  generalize e * f - d * g = E at *
  have p0 := Real.sqrt_pos.2 hP
  have r0 := Real.sqrt_pos.2 hR
  have x0 := Real.sqrt_pos.2 hX2
  have y0 := Real.sqrt_pos.2 hY2
  have p2 := Real.sq_sqrt hP.le
  have r2 := Real.sq_sqrt hR.le
  have x2 := Real.sq_sqrt hX2.le
  have y2 := Real.sq_sqrt hY2.le
  have hz : (√X2 * √(f + g * t) / (√Y2 * √(d + e * t))) ^ 2 = X2 * (f + g * t) / (Y2 * (d + e * t)) := by
    rw [div_pow, mul_pow, mul_pow, x2, r2, y2, p2]
  have hz1 : 1 - (√X2 * √(f + g * t) / (√Y2 * √(d + e * t))) ^ 2 = E * (2 * c * t + b + q) / (Y2 * (d + e * t)) := by
    rw [hz, ← i2, one_sub_div (by positivity)]
  have hz0 : 0 < √X2 * √(f + g * t) / (√Y2 * √(d + e * t)) := by positivity
  have hzp : 0 < 1 - (√X2 * √(f + g * t) / (√Y2 * √(d + e * t))) ^ 2 := by rw [hz1]; positivity
  have hzl : √X2 * √(f + g * t) / (√Y2 * √(d + e * t)) < 1 := by nlinarith
  have hsin : Real.sin (Real.arcsin (√X2 * √(f + g * t) / (√Y2 * √(d + e * t)))) = √X2 * √(f + g * t) / (√Y2 * √(d + e * t)) :=
    Real.sin_arcsin (by linarith) hzl.le
  have hM : 1 - X1 * Y2 / (Y1 * X2) * Real.sin (Real.arcsin (√X2 * √(f + g * t) / (√Y2 * √(d + e * t)))) ^ 2 = E * (2 * c * t + b - q) / (Y1 * (d + e * t)) := by
    rw [hsin, hz, ← i1, ← one_sub_div (mul_ne_zero Y0 hP.ne')]; field_simp
  have hN : 1 - e * Y2 / (g * X2) * Real.sin (Real.arcsin (√X2 * √(f + g * t) / (√Y2 * √(d + e * t)))) ^ 2 = -E / (g * (d + e * t)) := by
    rw [hsin, hz, ← i3, ← one_sub_div (mul_ne_zero g0 hP.ne')]; field_simp
  have hMp : 0 < E * (2 * c * t + b - q) / (Y1 * (d + e * t)) := by
    rw [show E * (2 * c * t + b - q) / (Y1 * (d + e * t)) = Y1 * (E * (2 * c * t + b - q)) / (Y1 ^ 2 * (d + e * t)) by field_simp]
    positivity
  have hN0 : -E / (g * (d + e * t)) ≠ 0 := div_ne_zero (neg_ne_zero.2 E0) (mul_ne_zero g0 hP.ne')
  have dom : RealEllipticPiDomain (e * Y2 / (g * X2)) (Real.arcsin (√X2 * √(f + g * t) / (√Y2 * √(d + e * t)))) (X1 * Y2 / (Y1 * X2)) :=
    ⟨realEllipticDomain_of_abs_le (Real.neg_pi_div_two_le_arcsin _) (Real.arcsin_le_pi_div_two _) (by rw [hM]; exact hMp), by rw [hN]; exact hN0, fun _ =>
      abs_lt.2 ⟨by linarith [Real.arcsin_pos.2 hz0, Real.pi_pos], Real.arcsin_lt_pi_div_two.2 hzl⟩⟩
  refine ⟨dom, ?_, hzl.le⟩
  have dz := ((dR.const_mul √X2).fun_div (dP.const_mul √Y2) (mul_pos y0 p0).ne')
  have da : HasDerivAt (fun v => Real.arcsin (√X2 * √(f + g * v) / (√Y2 * √(d + e * v)))) _ t :=
    HasDerivAt.comp (h₂ := Real.arcsin) t (Real.hasDerivAt_arcsin (by linarith) hzl.ne) dz
  refine ((hasDerivAt_realEllipticPi_comp (g := fun v => Real.arcsin (√X2 * √(f + g * v) / (√Y2 * √(d + e * v)))) dom da hM hN).const_mul _).congr_deriv ?_
  rw [hz1]
  have w0 : 0 < c * X2 * Y1 := by nlinarith [mul_pos hX2 hY1]
  have cE : 0 < -(c * E) := by linarith
  have key : √(E * (2 * c * t + b - q) / (Y1 * (d + e * t))) * √(E * (2 * c * t + b + q) / (Y2 * (d + e * t))) =
      2 * -(c * E) * √X2 * √(a + b * t + c * t ^ 2) / (√(c * X2 * Y1) * √Y2 * (d + e * t)) := by
    rw [← Real.sqrt_mul hMp.le]
    refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (by have := Real.sqrt_pos.2 hQ; have := Real.sqrt_pos.2 w0; positivity)).2 ?_
    rw [← sq, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, x2, y2, Real.sq_sqrt hQ.le, Real.sq_sqrt w0.le, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (c * E ^ 2 * X2 * Y1 * Y2 * (d + e * t) ^ 2) * h4
  have hS0 := Real.sqrt_pos.2 hMp
  have hT0 := Real.sqrt_pos.2 (hz1 ▸ hzp)
  have hQ0 := Real.sqrt_pos.2 hQ
  have hw0 := Real.sqrt_pos.2 w0
  have key2 : (√(E * (2 * c * t + b - q) / (Y1 * (d + e * t))))⁻¹ * (√(E * (2 * c * t + b + q) / (Y2 * (d + e * t))))⁻¹ =
      √(c * X2 * Y1) * √Y2 * (d + e * t) / (2 * -(c * E) * √X2 * √(a + b * t + c * t ^ 2)) := by
    rw [← mul_inv, key, inv_div]
  have key3 : ∀ p r x y : ℝ, p ≠ 0 → r ≠ 0 → x * (g / (2 * r)) * (y * p) - x * r * (y * (e / (2 * p))) = x * y * (g * p ^ 2 - e * r ^ 2) / (2 * r * p) :=
    fun p r x y h1 h2 => by field_simp
  rw [key3 _ _ _ _ p0.ne' r0.ne', p2, r2, i3]
  have assoc : ∀ C N S T D : ℝ, C * (N⁻¹ * S⁻¹ * (1 / T * D)) = C * N⁻¹ * (S⁻¹ * T⁻¹) * D := fun C N S T D => by rw [one_div]; ring
  rw [assoc, key2]
  generalize √(a + b * t + c * t ^ 2) = z at *
  generalize √(c * X2 * Y1) = w at *
  generalize √(d + e * t) = p at *
  generalize √(f + g * t) = r at *
  generalize √X2 = x at *
  generalize √Y2 = y at *
  rw [← p2]
  field_simp
  norm_num

end OSR.Toolkit
