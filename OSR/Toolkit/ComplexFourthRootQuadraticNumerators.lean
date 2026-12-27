module

public import OSR.Toolkit.BranchCuts
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexFourthRootQuadratic

/-!
# Antiderivatives of `x/((a + b x²)^(1/4) (c + d x²))` and `x²/((a + b x²)^(3/4) (c + d x²))` over ℂ

For `b c = 2 a d` and `b²/a` positive or negative, with the printed inverse tangents, off their branch cuts.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- **The antiderivative of `x²/((a + b x²)^(3/4) (c + d x²))` with `c = 2 a d/b` and `b²/a > 0`**. -/
theorem hasDerivAt_fourth_root_quadratic_square_pos {W : ℂ → ℂ} {a b c d q W' t : ℂ} (hW : HasDerivAt W W' t) (hW' : 2 * W t ^ 3 * W' = b * t)
    (hW4 : W t ^ 4 = a + b * t ^ 2) (hq : q ^ 4 * a = b ^ 2) (b0 : b ≠ 0) (q0 : q ≠ 0) (W0 : W t ≠ 0) (t0 : t ≠ 0)
    (d0 : d ≠ 0) (hc : b * c = 2 * a * d) (J0 : c + d * t ^ 2 ≠ 0)
    (h1 : 1 + 1 * ((b + q ^ 2 * W t ^ 2) * (q ^ 3 * t * W t)⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h2 : 1 + -1 * ((b - q ^ 2 * W t ^ 2) * (q ^ 3 * t * W t)⁻¹) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => -b * (a * d * q ^ 3)⁻¹ * ComplexFunctions.arctan ((b + q ^ 2 * W v ^ 2) * (q ^ 3 * v * W v)⁻¹) +
      b * (a * d * q ^ 3)⁻¹ * ComplexFunctions.arctanh ((b - q ^ 2 * W v ^ 2) * (q ^ 3 * v * W v)⁻¹)) (t ^ 2 * (W t ^ 3 * (c + d * t ^ 2))⁻¹) t := by
  have a0 : a ≠ 0 := fun h => pow_ne_zero 2 b0 (by rw [← hq, h, mul_zero])
  have D0 : q ^ 3 * t * W t ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 q0) t0) W0
  have dD := ((hasDerivAt_id' t).const_mul (q ^ 3)).fun_mul hW
  have d1 := hasDerivAt_quotient_of_mem_slitPlane hasDerivAt_complex_arctan_one_add_one_mul_sq (((hW.fun_pow 2).const_mul (q ^ 2)).const_add b) dD D0 h1
  have d2 := hasDerivAt_quotient_of_mem_slitPlane hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq (((hW.fun_pow 2).const_mul (q ^ 2)).const_sub b) dD D0 h2
  refine ((d1.const_mul _).fun_add (d2.const_mul _)).congr_deriv ?_
  have n1 : b + q ^ 2 * W t ^ 2 ≠ 0 ∨ True := .inr trivial
  have e1 := Complex.slitPlane_ne_zero h1
  have e2 := Complex.slitPlane_ne_zero h2
  clear d1 d2 h1 h2 hW dD n1
  generalize W t = w at *
  have J : c + d * t ^ 2 = d * b⁻¹ * (w ^ 4 + a) := by field_simp; linear_combination hc - d * hW4
  have M0 : w ^ 4 + a ≠ 0 := fun h => J0 (by rw [J, h, mul_zero])
  have qt : b * t ^ 2 = w ^ 4 - a := by linear_combination -hW4
  have wa : w ^ 4 - a ≠ 0 := qt ▸ mul_ne_zero b0 (pow_ne_zero 2 t0)
  have hy : W' * t = (w ^ 4 - a) * (2 * w ^ 3)⁻¹ := by field_simp; linear_combination t * hW' - hW4
  have q1 : (q ^ 3 * t * w) ^ 2 + 1 * (b + q ^ 2 * w ^ 2) ^ 2 = b * a⁻¹ * (w ^ 4 + a) * (q ^ 2 * w ^ 2 + b) := by
    field_simp
    linear_combination (q ^ 2 * t ^ 2 * w ^ 2 + w ^ 4) * hq + b * q ^ 2 * w ^ 2 * qt
  have q2 : (q ^ 3 * t * w) ^ 2 + -1 * (b - q ^ 2 * w ^ 2) ^ 2 = b * a⁻¹ * (w ^ 4 + a) * (q ^ 2 * w ^ 2 - b) := by
    field_simp
    linear_combination (q ^ 2 * t ^ 2 * w ^ 2 - w ^ 4) * hq + b * q ^ 2 * w ^ 2 * qt
  have p : (q ^ 2 * w ^ 2 + b) * (q ^ 2 * w ^ 2 - b) = b ^ 2 * a⁻¹ * (w ^ 4 - a) := by
    field_simp
    linear_combination w ^ 4 * hq
  have p0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 b0) (inv_ne_zero a0)) wa
  rw [← p] at p0
  have p1 := left_ne_zero_of_mul p0
  have p2 := right_ne_zero_of_mul p0
  obtain ⟨N1, n1⟩ : ∃ N, N = -(q ^ 3 * (2 * w ^ 3)⁻¹ * (q ^ 2 * w ^ 2 * (w ^ 4 + a) + b * (3 * w ^ 4 - a))) := ⟨_, rfl⟩
  obtain ⟨N2, n2⟩ : ∃ N, N = q ^ 3 * (2 * w ^ 3)⁻¹ * (q ^ 2 * w ^ 2 * (w ^ 4 + a) - b * (3 * w ^ 4 - a)) := ⟨_, rfl⟩
  have e1 : q ^ 2 * (((2 : ℕ) : ℂ) * w ^ (2 - 1) * W') * (q ^ 3 * t * w) - (b + q ^ 2 * w ^ 2) * (q ^ 3 * 1 * w + q ^ 3 * t * W') = N1 := by
    have : q ^ 2 * (((2 : ℕ) : ℂ) * w ^ (2 - 1) * W') * (q ^ 3 * t * w) - (b + q ^ 2 * w ^ 2) * (q ^ 3 * 1 * w + q ^ 3 * t * W') =
        q ^ 3 * ((q ^ 2 * w ^ 2 - b) * (W' * t) - (b * w + q ^ 2 * w ^ 3)) := by push_cast; ring
    rw [this, hy, n1]; field_simp; ring
  have e2 : -(q ^ 2 * (((2 : ℕ) : ℂ) * w ^ (2 - 1) * W')) * (q ^ 3 * t * w) - (b - q ^ 2 * w ^ 2) * (q ^ 3 * 1 * w + q ^ 3 * t * W') = N2 := by
    have : -(q ^ 2 * (((2 : ℕ) : ℂ) * w ^ (2 - 1) * W')) * (q ^ 3 * t * w) - (b - q ^ 2 * w ^ 2) * (q ^ 3 * 1 * w + q ^ 3 * t * W') =
        q ^ 3 * (-(q ^ 2 * w ^ 2 + b) * (W' * t) + (q ^ 2 * w ^ 3 - b * w)) := by push_cast; ring
    rw [this, hy, n2]; field_simp; ring
  have num : N1 * (q ^ 2 * w ^ 2 - b) - N2 * (q ^ 2 * w ^ 2 + b) = -(q ^ 3 * b ^ 2 * (a * w ^ 3)⁻¹ * (w ^ 4 - a) ^ 2) := by
    rw [n1, n2]; field_simp; linear_combination -(2 * w ^ 4 * (w ^ 4 + a)) * hq
  have dif : N1 * (q ^ 2 * w ^ 2 + b)⁻¹ - N2 * (q ^ 2 * w ^ 2 - b)⁻¹ = -(q ^ 3 * (w ^ 4 - a) * (w ^ 3)⁻¹) := by
    have : N1 * (q ^ 2 * w ^ 2 + b)⁻¹ - N2 * (q ^ 2 * w ^ 2 - b)⁻¹ =
        (N1 * (q ^ 2 * w ^ 2 - b) - N2 * (q ^ 2 * w ^ 2 + b)) * ((q ^ 2 * w ^ 2 + b) * (q ^ 2 * w ^ 2 - b))⁻¹ := by
      rw [mul_inv, sub_mul, mul_mul_mul_comm N1, mul_mul_mul_comm N2]
      field_simp
    rw [this, num, p]; field_simp
  rw [e1, e2, q1, q2, J, mul_inv _ (q ^ 2 * w ^ 2 + b), mul_inv _ (q ^ 2 * w ^ 2 - b)]
  have f : -b * (a * d * q ^ 3)⁻¹ * (b * a⁻¹ * (w ^ 4 + a))⁻¹ * (-(q ^ 3 * (w ^ 4 - a) * (w ^ 3)⁻¹)) = t ^ 2 * (w ^ 3 * (d * b⁻¹ * (w ^ 4 + a)))⁻¹ := by
    rw [← qt]; field_simp
  rw [← f, ← dif]
  ring

/-- **The antiderivative of `x²/((a + b x²)^(3/4) (c + d x²))` with `c = 2 a d/b` and `b²/a < 0`**. -/
theorem hasDerivAt_fourth_root_quadratic_square_neg {W : ℂ → ℂ} {a b c d q r W' t : ℂ} (hW : HasDerivAt W W' t) (hW' : 2 * W t ^ 3 * W' = b * t)
    (hW4 : W t ^ 4 = a + b * t ^ 2) (hq : q ^ 4 * a = -b ^ 2) (b0 : b ≠ 0) (q0 : q ≠ 0) (W0 : W t ≠ 0) (hr : r ^ 2 = 2)
    (d0 : d ≠ 0) (hc : b * c = 2 * a * d) (J0 : c + d * t ^ 2 ≠ 0)
    (h1 : 1 + 1 * (q * t * (r * W t)⁻¹) ^ 2 ∈ Complex.slitPlane) (h2 : 1 + -1 * (q * t * (r * W t)⁻¹) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => -b * (r * a * d * q ^ 3)⁻¹ * ComplexFunctions.arctan (q * v * (r * W v)⁻¹) +
      b * (r * a * d * q ^ 3)⁻¹ * ComplexFunctions.arctanh (q * v * (r * W v)⁻¹)) (t ^ 2 * (W t ^ 3 * (c + d * t ^ 2))⁻¹) t := by
  have a0 : a ≠ 0 := fun h => pow_ne_zero 2 b0 (by rw [← neg_neg (b ^ 2), ← hq, h, mul_zero, neg_zero])
  have r0 : r ≠ 0 := fun h => by norm_num [h] at hr
  have D0 : r * W t ≠ 0 := mul_ne_zero r0 W0
  have dN := (hasDerivAt_id' t).const_mul q
  have d1 := hasDerivAt_quotient_of_mem_slitPlane hasDerivAt_complex_arctan_one_add_one_mul_sq dN (hW.const_mul r) D0 h1
  have d2 := hasDerivAt_quotient_of_mem_slitPlane hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq dN (hW.const_mul r) D0 h2
  refine ((d1.const_mul _).fun_add (d2.const_mul _)).congr_deriv ?_
  clear d1 d2 h1 h2 hW dN D0
  generalize W t = w at *
  have J : c + d * t ^ 2 = d * b⁻¹ * (w ^ 4 + a) := by field_simp; linear_combination hc - d * hW4
  have M0 : w ^ 4 + a ≠ 0 := fun h => J0 (by rw [J, h, mul_zero])
  have num : q * 1 * (r * w) - q * t * (r * W') = q * r * (w ^ 4 + a) * (2 * w ^ 3)⁻¹ := by
    field_simp
    linear_combination -hW' * t + hW4
  have p : ((r * w) ^ 2 + 1 * (q * t) ^ 2) * ((r * w) ^ 2 + -1 * (q * t) ^ 2) = (w ^ 4 + a) ^ 2 * a⁻¹ := by
    field_simp
    linear_combination a * w ^ 4 * (r ^ 2 + 2) * hr - t ^ 4 * hq - (b * t ^ 2 + w ^ 4 - a) * hW4
  have p0 := mul_ne_zero (pow_ne_zero 2 M0) (inv_ne_zero a0)
  rw [← p] at p0
  have p1 := left_ne_zero_of_mul p0
  have p2 := right_ne_zero_of_mul p0
  have dif : ((r * w) ^ 2 + 1 * (q * t) ^ 2)⁻¹ - ((r * w) ^ 2 + -1 * (q * t) ^ 2)⁻¹ = -(2 * q ^ 2 * t ^ 2 * a * ((w ^ 4 + a) ^ 2)⁻¹) := by
    rw [inv_sub_inv p1 p2, p]
    field_simp
    ring
  have f : -b * (r * a * d * q ^ 3)⁻¹ * (q * r * (w ^ 4 + a) * (2 * w ^ 3)⁻¹) * (-(2 * q ^ 2 * t ^ 2 * a * ((w ^ 4 + a) ^ 2)⁻¹)) =
      t ^ 2 * (w ^ 3 * (d * b⁻¹ * (w ^ 4 + a)))⁻¹ := by field_simp
  rw [num, J, ← f, ← dif]
  ring

/-- **The antiderivative of `x/((a + b x²)^(1/4) (c + d x²))` with `c = 2 a d/b`**. -/
theorem hasDerivAt_fourth_root_quadratic_first_power {W : ℂ → ℂ} {a b c d q r W' t : ℂ} (hW : HasDerivAt W W' t) (hW' : 2 * W t ^ 3 * W' = b * t)
    (hW4 : W t ^ 4 = a + b * t ^ 2) (hq : q ^ 4 = a) (b0 : b ≠ 0) (q0 : q ≠ 0) (W0 : W t ≠ 0) (hr : r ^ 2 = 2)
    (d0 : d ≠ 0) (hc : b * c = 2 * a * d) (J0 : c + d * t ^ 2 ≠ 0)
    (h1 : 1 + 1 * ((q ^ 2 - W t ^ 2) * (r * q * W t)⁻¹) ^ 2 ∈ Complex.slitPlane) (h2 : 1 + -1 * ((q ^ 2 + W t ^ 2) * (r * q * W t)⁻¹) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => -(r * q * d)⁻¹ * ComplexFunctions.arctan ((q ^ 2 - W v ^ 2) * (r * q * W v)⁻¹) +
      -(r * q * d)⁻¹ * ComplexFunctions.arctanh ((q ^ 2 + W v ^ 2) * (r * q * W v)⁻¹)) (t * (W t * (c + d * t ^ 2))⁻¹) t := by
  have r0 : r ≠ 0 := fun h => by norm_num [h] at hr
  have D0 : r * q * W t ≠ 0 := mul_ne_zero (mul_ne_zero r0 q0) W0
  have d1 := hasDerivAt_quotient_of_mem_slitPlane hasDerivAt_complex_arctan_one_add_one_mul_sq ((hW.fun_pow 2).const_sub (q ^ 2)) (hW.const_mul (r * q)) D0 h1
  have d2 := hasDerivAt_quotient_of_mem_slitPlane hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq ((hW.fun_pow 2).const_add (q ^ 2)) (hW.const_mul (r * q)) D0 h2
  refine ((d1.const_mul _).fun_add (d2.const_mul _)).congr_deriv ?_
  clear d1 d2 h1 h2 hW D0
  generalize W t = w at *
  have J : c + d * t ^ 2 = d * b⁻¹ * (w ^ 4 + a) := by field_simp; linear_combination hc - d * hW4
  have M0 : w ^ 4 + a ≠ 0 := fun h => J0 (by rw [J, h, mul_zero])
  have ht : t = 2 * w ^ 3 * W' * b⁻¹ := by field_simp; linear_combination -hW'
  have q1 : (r * q * w) ^ 2 + 1 * (q ^ 2 - w ^ 2) ^ 2 = w ^ 4 + a := by linear_combination q ^ 2 * w ^ 2 * hr + hq
  have q2 : (r * q * w) ^ 2 + -1 * (q ^ 2 + w ^ 2) ^ 2 = -(w ^ 4 + a) := by linear_combination q ^ 2 * w ^ 2 * hr - hq
  rw [q1, q2, J, ht]
  push_cast
  field_simp
  ring

/-- The listed expressions of the rule with `x/((a + b x²)^(1/4) (c + d x²))` vary. -/
theorem fourth_root_quadratic_first_power_varies {ε a b q r t : ℂ} (hε : ε ^ 2 = 1) (hq : q ^ 4 = a) (b0 : b ≠ 0) (q0 : q ≠ 0) (hr : r ^ 2 = 2)
    (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane) :
    HasNonzeroDerivativeNear t (fun v => 1 + ε * ((q ^ 2 - ε * ((a + b * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 2) * (r * q * (a + b * v ^ 2) ^ (4⁻¹ : ℂ))⁻¹) ^ 2) := by
  have a0 : a ≠ 0 := hq ▸ pow_ne_zero 4 q0
  have ε0 : ε ≠ 0 := fun h => by norm_num [h] at hε
  obtain ⟨hS, hd⟩ := fourth_root_quadratic_varies b0 hu
  have P1 := hS.eventually_eval_ne_zero hd .X 1 (by simp)
  have P2 := hS.eventually_eval_ne_zero hd (.X ^ 2 - .C a) 0 (by simp [a0])
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C] at P1 P2
  refine hS.of_eventually_comp (g := fun z => ε * (2 * q ^ 2)⁻¹ * (z + a * z⁻¹))
    (g' := fun z => ε * (2 * q ^ 2)⁻¹ * ((z ^ 2 - a) * (z ^ 2)⁻¹)) ?_ ?_
  · filter_upwards [P1, P2] with v h1 h2
    generalize ((a + b * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 2 = z at *
    refine ⟨(((hasDerivAt_id' _).fun_add ((hasDerivAt_inv h1).const_mul a)).const_mul _).congr_deriv ?_,
      mul_ne_zero (mul_ne_zero ε0 (inv_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 q0)))) (mul_ne_zero h2 (inv_ne_zero (pow_ne_zero 2 h1)))⟩
    field_simp
    ring
  · filter_upwards [nhdsWithin_le_nhds hu] with v hv
    have w0 := (complex_fourth_root_of_quadratic hv).1
    generalize (a + b * v ^ 2) ^ (4⁻¹ : ℂ) = w at *
    rw [mul_pow, inv_pow, mul_pow, mul_pow, hr]
    field_simp
    linear_combination (ε * w ^ 4 - 2 * q ^ 2 * w ^ 2) * hε + ε * hq

end OSR.Toolkit
