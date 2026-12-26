module

public import OSR.Heads.EllipticPi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Toolkit.EllipticReal

/-!
# A logarithm and elliptic integrals without a pole between the zeros of `d + e x²`, over ℝ

For `d e < 0` the usual antiderivative of `(1 + q² x²)/((d + e x²) √(a + c x⁴))` with `q⁴ = c/a` has the characteristic
`n > 1`, and its two terms have poles at `x² = -a e/(c d)`, where the integrand is regular. The change of characteristic
`n ↦ 1/(2 n)` moves the poles into one logarithm, which has them only where `d + e x² = 0`.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR.Heads Filter Topology

variable {a c d e q K t : ℝ} {A : ℝ → ℝ}

/-- The product of the two terms in the logarithm. -/
theorem regular_logarithm_product (hc : c = a * q ^ 4) (d0 : d ≠ 0) (e0 : e ≠ 0) (hp : 0 ≤ a + c * t ^ 4)
    (hK : K ^ 2 = -(c * d * e⁻¹) + -(a * e * d⁻¹)) :
    (a * (d * (e - q ^ 2 * d) - (e + q ^ 2 * d) ^ 2 * t ^ 2 - q ^ 2 * e * (e - q ^ 2 * d) * t ^ 4) + 2 * d * e * K * t * √(a + c * t ^ 4)) *
      (a * (d * (e - q ^ 2 * d) - (e + q ^ 2 * d) ^ 2 * t ^ 2 - q ^ 2 * e * (e - q ^ 2 * d) * t ^ 4) - 2 * d * e * K * t * √(a + c * t ^ 4)) =
    a ^ 2 * (d + e * t ^ 2) ^ 2 * ((e - q ^ 2 * d) ^ 2 * (1 + q ^ 2 * t ^ 2) ^ 2 + 8 * (q ^ 2 * d) * e * (q ^ 2 * t ^ 2)) := by
  have h1 := Real.sq_sqrt hp
  have h2 : d * e * K ^ 2 = -(a * (q ^ 4 * d ^ 2 + e ^ 2)) := by rw [hK, hc]; field_simp; ring
  generalize √(a + c * t ^ 4) = S at *
  subst hc
  linear_combination (-4 * d ^ 2 * e ^ 2 * K ^ 2 * t ^ 2) * h1 - 4 * d * e * t ^ 2 * (a + a * q ^ 4 * t ^ 4) * h2

/-- The second factor of that product is positive. -/
theorem regular_logarithm_factor_pos (hq : 0 < q) (hde : d * e < 0) :
    0 < (e - q ^ 2 * d) ^ 2 * (1 + q ^ 2 * t ^ 2) ^ 2 + 8 * (q ^ 2 * d) * e * (q ^ 2 * t ^ 2) := by
  have h1 : 0 < e ^ 2 := by have : e ≠ 0 := right_ne_zero_of_mul hde.ne; positivity
  have h2 : 0 < (e - q ^ 2 * d) ^ 2 := by nlinarith [mul_pos (pow_pos hq 2) (neg_pos.2 hde), sq_nonneg (q ^ 2 * d)]
  have h3 : (e - q ^ 2 * d) ^ 2 * (1 + q ^ 2 * t ^ 2) ^ 2 + 8 * (q ^ 2 * d) * e * (q ^ 2 * t ^ 2) =
    (e - q ^ 2 * d) ^ 2 * (1 + (q ^ 2 * t ^ 2) ^ 2) + 2 * (e + q ^ 2 * d) ^ 2 * (q ^ 2 * t ^ 2) := by ring
  rw [h3]; positivity

/-- The characteristic `1/(2 n)` is less than 1. -/
theorem reciprocal_characteristic_lt_one (hq : 0 < q) (hde : d * e < 0) : -2 * (q ^ 2 * d) * e / (e - q ^ 2 * d) ^ 2 < 1 := by
  have h1 : 0 < e ^ 2 := by have : e ≠ 0 := right_ne_zero_of_mul hde.ne; positivity
  have h2 : 0 < (e - q ^ 2 * d) ^ 2 := by nlinarith [mul_pos (pow_pos hq 2) (neg_pos.2 hde), sq_nonneg (q ^ 2 * d)]
  rw [div_lt_one h2]; nlinarith [sq_nonneg (q ^ 2 * d)]

/-- The antiderivative with one logarithm and two elliptic integrals. -/
theorem hasDerivAt_regular_logarithm_add_elliptic (ha : 0 < a) (hq : 0 < q) (hc : c = a * q ^ 4) (hde : d * e < 0)
    (hp : 0 < a + c * t ^ 4) (hK0 : 0 < K) (hK : K ^ 2 = -(c * d * e⁻¹) + -(a * e * d⁻¹)) (ht : d + e * t ^ 2 ≠ 0) (C : ℝ) :
    HasDerivAt (fun v => C * (e - q ^ 2 * d) / (4 * d * e * K) *
        (Real.log (a * (d * (e - q ^ 2 * d) - (e + q ^ 2 * d) ^ 2 * v ^ 2 - q ^ 2 * e * (e - q ^ 2 * d) * v ^ 4) + 2 * d * e * K * v * √(a + c * v ^ 4)) -
        Real.log (a * (d * (e - q ^ 2 * d) - (e + q ^ 2 * d) ^ 2 * v ^ 2 - q ^ 2 * e * (e - q ^ 2 * d) * v ^ 4) - 2 * d * e * K * v * √(a + c * v ^ 4))) +
      C * (q ^ 2 * d + e) / (4 * d * e * q * √a) * (realEllipticF (2 * Real.arctan (q * v)) 2⁻¹ -
        realEllipticPi (-2 * (q ^ 2 * d) * e / (e - q ^ 2 * d) ^ 2) (2 * Real.arctan (q * v)) 2⁻¹))
      (C * (1 + q ^ 2 * t ^ 2) * ((√(a + c * t ^ 4))⁻¹ * (d + e * t ^ 2)⁻¹)) t := by
  have d0 : d ≠ 0 := left_ne_zero_of_mul hde.ne
  have e0 : e ≠ 0 := right_ne_zero_of_mul hde.ne
  have hm : (2⁻¹ : ℝ) < 1 := by norm_num
  have hA : a + c * t ^ 4 = a * ((1 + (q * t) ^ 2) ^ 2 - 4 * 2⁻¹ * (q * t) ^ 2) := by rw [hc]; ring
  have hR := regular_logarithm_factor_pos (t := t) hq hde
  have hPr := regular_logarithm_product (t := t) hc d0 e0 hp.le hK
  have h0 := hPr ▸ mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha.ne') (pow_ne_zero 2 ht)) hR.ne'
  have n1 := left_ne_zero_of_mul h0
  have n2 := right_ne_zero_of_mul h0
  have hE0 : e - q ^ 2 * d ≠ 0 := fun h => by
    have : e = q ^ 2 * d := by linarith
    rw [this] at hde; nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg d)]
  have dG : HasDerivAt (fun v => a + c * v ^ 4) (4 * c * t ^ 3) t :=
    (((hasDerivAt_id' t).fun_pow 4).const_mul c).const_add a |>.congr_deriv (by simp; ring)
  have dS := dG.sqrt hp.ne'
  have dV := ((hasDerivAt_id' t).const_mul (2 * d * e * K)).fun_mul dS
  have dW : HasDerivAt (fun v => a * (d * (e - q ^ 2 * d) - (e + q ^ 2 * d) ^ 2 * v ^ 2 - q ^ 2 * e * (e - q ^ 2 * d) * v ^ 4))
      (a * (-((e + q ^ 2 * d) ^ 2 * (2 * t)) - q ^ 2 * e * (e - q ^ 2 * d) * (4 * t ^ 3))) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul ((e + q ^ 2 * d) ^ 2)).const_sub (d * (e - q ^ 2 * d)) |>.fun_sub
      (((hasDerivAt_id' t).fun_pow 4).const_mul (q ^ 2 * e * (e - q ^ 2 * d)))).const_mul a |>.congr_deriv (by simp)
  have dF := hasDerivAt_ellipticF_two_mul_arctan (A := fun v => a + c * v ^ 4) ha hp hm hA
  have dP := (hasDerivAt_ellipticPi_two_mul_arctan (A := fun v => a + c * v ^ 4) ha hp hm (reciprocal_characteristic_lt_one hq hde) hA).2
  refine ((((dW.fun_add dV).log n1).fun_sub ((dW.fun_sub dV).log n2)).const_mul (C * (e - q ^ 2 * d) / (4 * d * e * K)) |>.fun_add
    ((dF.fun_sub dP).const_mul (C * (q ^ 2 * d + e) / (4 * d * e * q * √a)))).congr_deriv ?_
  have h4 : (1 + (q * t) ^ 2) ^ 2 - 4 * (-2 * (q ^ 2 * d) * e / (e - q ^ 2 * d) ^ 2) * (q * t) ^ 2 =
      ((e - q ^ 2 * d) ^ 2 * (1 + q ^ 2 * t ^ 2) ^ 2 + 8 * (q ^ 2 * d) * e * (q ^ 2 * t ^ 2)) / (e - q ^ 2 * d) ^ 2 := by field_simp; ring
  rw [h4, div_sub_div _ _ n1 n2, hPr]
  have hS := Real.sq_sqrt hp.le
  have r1 := Real.sqrt_pos.2 hp
  have r2 := Real.sqrt_pos.2 ha
  have key : (e - q ^ 2 * d) * (a * (d * (e - q ^ 2 * d) - (e + q ^ 2 * d) ^ 2 * t ^ 2 - q ^ 2 * e * (e - q ^ 2 * d) * t ^ 4) * (a + c * t ^ 4 + 2 * c * t ^ 4) -
        a * (-((e + q ^ 2 * d) ^ 2 * (2 * t)) - q ^ 2 * e * (e - q ^ 2 * d) * (4 * t ^ 3)) * t * (a + c * t ^ 4)) =
      a ^ 2 * (d + e * t ^ 2) * ((1 + q ^ 2 * t ^ 2) * ((e - q ^ 2 * d) ^ 2 * (1 + q ^ 2 * t ^ 2) ^ 2 + 8 * (q ^ 2 * d) * e * (q ^ 2 * t ^ 2)) -
        4 * (q ^ 2 * d + e) * q ^ 2 * (q ^ 2 * t ^ 2) * (d + e * t ^ 2)) := by rw [hc]; ring
  generalize hW : a * (d * (e - q ^ 2 * d) - (e + q ^ 2 * d) ^ 2 * t ^ 2 - q ^ 2 * e * (e - q ^ 2 * d) * t ^ 4) = W at *
  generalize hW' : a * (-((e + q ^ 2 * d) ^ 2 * (2 * t)) - q ^ 2 * e * (e - q ^ 2 * d) * (4 * t ^ 3)) = W' at *
  generalize hRR : (e - q ^ 2 * d) ^ 2 * (1 + q ^ 2 * t ^ 2) ^ 2 + 8 * (q ^ 2 * d) * e * (q ^ 2 * t ^ 2) = R at *
  generalize hDD : d + e * t ^ 2 = D at *
  have a0 := ha.ne'
  have K0 := hK0.ne'
  have q0 := hq.ne'
  have R0 := hR.ne'
  have e1 : ∀ S : ℝ, S ≠ 0 → S ^ 2 = a + c * t ^ 4 → (W' + (2 * d * e * K * 1 * S + 2 * d * e * K * t * (4 * c * t ^ 3 / (2 * S)))) * (W - 2 * d * e * K * t * S) -
      (W + 2 * d * e * K * t * S) * (W' - (2 * d * e * K * 1 * S + 2 * d * e * K * t * (4 * c * t ^ 3 / (2 * S)))) =
      4 * d * e * K / S * (W * (a + c * t ^ 4 + 2 * c * t ^ 4) - W' * t * (a + c * t ^ 4)) := by
    intro S s0 h
    rw [← h]; field_simp; ring
  rw [e1 _ r1.ne' hS, show W * (a + c * t ^ 4 + 2 * c * t ^ 4) - W' * t * (a + c * t ^ 4) = a ^ 2 * D * ((1 + q ^ 2 * t ^ 2) * R -
        4 * (q ^ 2 * d + e) * q ^ 2 * (q ^ 2 * t ^ 2) * D) / (e - q ^ 2 * d) by rw [eq_div_iff hE0]; linear_combination key]
  have e2 : (e - q ^ 2 * d) ^ 2 * (1 + (q * t) ^ 2) ^ 2 = R - 8 * (q ^ 2 * d) * e * (q ^ 2 * t ^ 2) := by rw [← hRR]; ring
  rw [show 2 * q * √a * (1 + (q * t) ^ 2) ^ 2 / (√(a + c * t ^ 4) * (R / (e - q ^ 2 * d) ^ 2)) =
    2 * q * √a * ((e - q ^ 2 * d) ^ 2 * (1 + (q * t) ^ 2) ^ 2) / (√(a + c * t ^ 4) * R) by field_simp, e2]
  generalize √(a + c * t ^ 4) = S at *
  generalize √a = Y at *
  field_simp
  ring

end OSR.Toolkit
