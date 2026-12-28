module

public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ExcludedPoints

/-!
# Antiderivatives of `(a + b x²)^(-1/4) (c + d x²)⁻¹` over ℂ

For `b c = 2 a d` and `b²/a` positive or negative, with the printed inverse tangents, off their branch cuts.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The complex square root is the square of the principal fourth root. -/
theorem complex_sqrt_eq_fourth_root_sq (z : ℂ) : ComplexFunctions.sqrt z = (z ^ (4⁻¹ : ℂ)) ^ 2 := by
  rw [← Complex.cpow_nat_mul, ComplexFunctions.sqrt]
  norm_num

/-- The fourth power of the principal fourth root. -/
theorem complex_fourth_root_pow_four (z : ℂ) : (z ^ (4⁻¹ : ℂ)) ^ 4 = z := by
  rw [← Complex.cpow_nat_mul]
  norm_num

/-- The principal fourth root `W` of `a + b x²`. -/
theorem complex_fourth_root_of_quadratic {a b v : ℂ} (hv : a + b * v ^ 2 ∈ Complex.slitPlane) :
    (a + b * v ^ 2) ^ (4⁻¹ : ℂ) ≠ 0 ∧
      ∃ W', HasDerivAt (fun v => (a + b * v ^ 2) ^ (4⁻¹ : ℂ)) W' v ∧ 2 * ((a + b * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 3 * W' = b * v := by
  have h0 := Complex.slitPlane_ne_zero hv
  have w0 : (a + b * v ^ 2) ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl h0)
  have hU : HasDerivAt (fun v : ℂ => a + b * v ^ 2) (b * (2 * v)) v := by
    simpa using (((hasDerivAt_id' v).fun_pow 2).const_mul b).const_add a
  refine ⟨w0, _, hU.cpow_const (c := 4⁻¹) hv, ?_⟩
  rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
  have h4 := complex_fourth_root_pow_four (a + b * v ^ 2)
  generalize (a + b * v ^ 2) ^ (4⁻¹ : ℂ) = w at *
  rw [← h4]
  field_simp
  ring

/-- **The antiderivative of the rule with `c = 2 a d/b` and `b²/a > 0`**. -/
theorem hasDerivAt_fourth_root_quadratic_pos {W : ℂ → ℂ} {a b c d q W' t : ℂ} (hW : HasDerivAt W W' t) (hW' : 2 * W t ^ 3 * W' = b * t)
    (hW4 : W t ^ 4 = a + b * t ^ 2) (hq : q ^ 4 * a = b ^ 2) (b0 : b ≠ 0) (q0 : q ≠ 0) (W0 : W t ≠ 0) (t0 : t ≠ 0)
    (d0 : d ≠ 0) (hc : b * c = 2 * a * d) (J0 : c + d * t ^ 2 ≠ 0)
    (h1 : 1 + 1 * ((b + q ^ 2 * W t ^ 2) * (q ^ 3 * t * W t)⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h2 : 1 + -1 * ((b - q ^ 2 * W t ^ 2) * (q ^ 3 * t * W t)⁻¹) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => -b * (2 * a * d * q)⁻¹ * ComplexFunctions.arctan ((b + q ^ 2 * W v ^ 2) * (q ^ 3 * v * W v)⁻¹) +
      -b * (2 * a * d * q)⁻¹ * ComplexFunctions.arctanh ((b - q ^ 2 * W v ^ 2) * (q ^ 3 * v * W v)⁻¹)) (W t * (c + d * t ^ 2))⁻¹ t := by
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
  have num : N1 * (q ^ 2 * w ^ 2 - b) + N2 * (q ^ 2 * w ^ 2 + b) = -2 * b * q ^ 5 * (w ^ 4 - a) * w⁻¹ := by
    rw [n1, n2]; field_simp; ring
  have sum : N1 * (q ^ 2 * w ^ 2 + b)⁻¹ + N2 * (q ^ 2 * w ^ 2 - b)⁻¹ = -2 * a * q ^ 5 * (b * w)⁻¹ := by
    have : N1 * (q ^ 2 * w ^ 2 + b)⁻¹ + N2 * (q ^ 2 * w ^ 2 - b)⁻¹ =
        (N1 * (q ^ 2 * w ^ 2 - b) + N2 * (q ^ 2 * w ^ 2 + b)) * ((q ^ 2 * w ^ 2 + b) * (q ^ 2 * w ^ 2 - b))⁻¹ := by
      rw [mul_inv, add_mul, mul_mul_mul_comm N1, mul_mul_mul_comm N2]
      field_simp
    rw [this, num, p]; field_simp
  rw [e1, e2, q1, q2, J, mul_inv _ (q ^ 2 * w ^ 2 + b), mul_inv _ (q ^ 2 * w ^ 2 - b)]
  have f : -b * (2 * a * d * q)⁻¹ * (b * a⁻¹ * (w ^ 4 + a))⁻¹ * (-2 * a * q ^ 5 * (b * w)⁻¹) = (w * (d * b⁻¹ * (w ^ 4 + a)))⁻¹ := by
    field_simp
    linear_combination hq
  rw [← f, ← sum]
  ring

/-- **The antiderivative of the rule with `c = 2 a d/b` and `b²/a < 0`**. -/
theorem hasDerivAt_fourth_root_quadratic_neg {W : ℂ → ℂ} {a b c d q r W' t : ℂ} (hW : HasDerivAt W W' t) (hW' : 2 * W t ^ 3 * W' = b * t)
    (hW4 : W t ^ 4 = a + b * t ^ 2) (hq : q ^ 4 * a = -b ^ 2) (b0 : b ≠ 0) (q0 : q ≠ 0) (W0 : W t ≠ 0) (hr : r ^ 2 = 2)
    (d0 : d ≠ 0) (hc : b * c = 2 * a * d) (J0 : c + d * t ^ 2 ≠ 0)
    (h1 : 1 + 1 * (q * t * (r * W t)⁻¹) ^ 2 ∈ Complex.slitPlane) (h2 : 1 + -1 * (q * t * (r * W t)⁻¹) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => b * (2 * r * a * d * q)⁻¹ * ComplexFunctions.arctan (q * v * (r * W v)⁻¹) +
      b * (2 * r * a * d * q)⁻¹ * ComplexFunctions.arctanh (q * v * (r * W v)⁻¹)) (W t * (c + d * t ^ 2))⁻¹ t := by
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
  have sum : ((r * w) ^ 2 + 1 * (q * t) ^ 2)⁻¹ + ((r * w) ^ 2 + -1 * (q * t) ^ 2)⁻¹ = 4 * w ^ 2 * a * ((w ^ 4 + a) ^ 2)⁻¹ := by
    rw [inv_add_inv p1 p2, p]
    field_simp
    linear_combination 2 * w ^ 2 * hr
  rw [num, J, ← mul_add, ← mul_add, sum]
  field_simp
  norm_num

/-- The square root `w` of `a + b x²` varies, and so do the listed expressions of the rules with `c = 2 a d/b`. -/
theorem fourth_root_quadratic_varies {a b t : ℂ} (b0 : b ≠ 0) (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane) :
    HasNonzeroDerivativeNear t (fun v => ((a + b * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 2) ∧
      (∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => ((a + b * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 2) v) := by
  refine ⟨⟨deriv fun v => ((a + b * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 2, ?_⟩, hu.mono fun v hv => ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hu, eventually_ne_zero_linear 0 (one_ne_zero (α := ℂ)) t] with v hv v0
    obtain ⟨w0, W', hW, e⟩ := complex_fourth_root_of_quadratic hv
    refine ⟨(hW.fun_pow 2).differentiableAt.hasDerivAt, ?_⟩
    rw [(hW.fun_pow 2).deriv]
    refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ w0)) fun h0 => ?_
    rw [h0, mul_zero] at e
    exact mul_ne_zero b0 (by simpa using v0) e.symm
  · obtain ⟨w0, W', hW, -⟩ := complex_fourth_root_of_quadratic hv
    exact (hW.fun_pow 2).differentiableAt

/-- The listed expressions of the rule with `b²/a > 0` vary: `ε = 1` for `arctan` and `ε = -1` for `arctanh`. -/
theorem fourth_root_quadratic_pos_varies {ε a b q t : ℂ} (hε : ε ^ 2 = 1) (hq : q ^ 4 * a = b ^ 2) (b0 : b ≠ 0) (q0 : q ≠ 0)
    (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane) :
    HasNonzeroDerivativeNear t (fun v => 1 + ε * ((b + ε * q ^ 2 * ((a + b * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 2) *
      (q ^ 3 * v * (a + b * v ^ 2) ^ (4⁻¹ : ℂ))⁻¹) ^ 2) := by
  have a0 : a ≠ 0 := fun h => pow_ne_zero 2 b0 (by rw [← hq, h, mul_zero])
  have ε0 : ε ≠ 0 := fun h => by norm_num [h] at hε
  obtain ⟨hS, hd⟩ := fourth_root_quadratic_varies b0 hu
  have P1 := hS.eventually_eval_ne_zero hd .X 1 (by simp)
  have P2 := hS.eventually_eval_ne_zero hd (.X ^ 2 - .C a) 0 (by simp [a0])
  have P3 := hS.eventually_eval_ne_zero hd (-.C (ε * b) * .X ^ 4 - 4 * .C (a * q ^ 2) * .X ^ 3 - 4 * .C (ε * a * b) * .X ^ 2 + .C (ε * a ^ 2 * b)) 0
    (by simp [a0, b0, ε0])
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_neg, Polynomial.eval_ofNat] at P1 P2 P3
  refine hS.of_eventually_comp (g := fun z => (z ^ 2 + a) * (q ^ 2 * z + ε * b) * (q ^ 2 * (z * (z ^ 2 - a)))⁻¹)
    (g' := fun z => (-(ε * b) * z ^ 4 - 4 * (a * q ^ 2) * z ^ 3 - 4 * (ε * a * b) * z ^ 2 + ε * a ^ 2 * b) * (q ^ 2 * (z * (z ^ 2 - a)) ^ 2)⁻¹) ?_ ?_
  · filter_upwards [P1, P2, P3] with v h1 h2 h3
    generalize ((a + b * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 2 = z at *
    have d2 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z) z := by simpa using (hasDerivAt_id' z).fun_pow 2
    have d := ((d2.add_const a).fun_mul (((hasDerivAt_id' z).const_mul (q ^ 2)).add_const (ε * b))).fun_mul
      ((((hasDerivAt_id' z).fun_mul (d2.sub_const a)).const_mul (q ^ 2)).fun_inv (mul_ne_zero (pow_ne_zero 2 q0) (mul_ne_zero h1 h2)))
    refine ⟨d.congr_deriv ?_, mul_ne_zero h3 (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 q0) (pow_ne_zero 2 (mul_ne_zero h1 h2))))⟩
    field_simp
    ring
  · filter_upwards [nhdsWithin_le_nhds hu, eventually_ne_zero_linear 0 (one_ne_zero (α := ℂ)) t, P2] with v hv h0 h2
    have v0 : v ≠ 0 := by simpa using h0
    have w0 := (complex_fourth_root_of_quadratic hv).1
    have w4 := complex_fourth_root_pow_four (a + b * v ^ 2)
    generalize (a + b * v ^ 2) ^ (4⁻¹ : ℂ) = w at *
    have h2' : w ^ 4 - a ≠ 0 := by convert h2 using 1; ring
    have e : (w ^ 2) ^ 2 - a = w ^ 4 - a := by ring
    rw [e]
    have qt : b * v ^ 2 = w ^ 4 - a := by linear_combination -w4
    have hb : b * ((q ^ 3 * v * w) ^ 2 + ε * (b + ε * q ^ 2 * w ^ 2) ^ 2) = q ^ 4 * ((w ^ 2) ^ 2 + a) * (q ^ 2 * w ^ 2 + ε * b) := by
      linear_combination q ^ 6 * w ^ 2 * qt - (ε * b + 2 * q ^ 2 * w ^ 2) * hq + (ε * b * q ^ 4 * w ^ 4 + 2 * b ^ 2 * q ^ 2 * w ^ 2) * hε
    rw [← qt]
    field_simp
    linear_combination hb

/-- The listed expressions of the rule with `b²/a < 0` vary: `ε = 1` for `arctan` and `ε = -1` for `arctanh`. -/
theorem fourth_root_quadratic_neg_varies {ε a b q r t : ℂ} (hε : ε ^ 2 = 1) (hq : q ^ 4 * a = -b ^ 2) (b0 : b ≠ 0) (q0 : q ≠ 0) (hr : r ^ 2 = 2)
    (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane) :
    HasNonzeroDerivativeNear t (fun v => 1 + ε * (q * v * (r * (a + b * v ^ 2) ^ (4⁻¹ : ℂ))⁻¹) ^ 2) := by
  have a0 : a ≠ 0 := fun h => pow_ne_zero 2 b0 (by rw [← neg_neg (b ^ 2), ← hq, h, mul_zero, neg_zero])
  have ε0 : ε ≠ 0 := fun h => by norm_num [h] at hε
  obtain ⟨hS, hd⟩ := fourth_root_quadratic_varies b0 hu
  have P1 := hS.eventually_eval_ne_zero hd .X 1 (by simp)
  have P2 := hS.eventually_eval_ne_zero hd (.X ^ 2 + .C a) 0 (by simp [a0])
  simp only [Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C] at P1 P2
  refine hS.of_eventually_comp (g := fun z => 1 + ε * q ^ 2 * (2 * b)⁻¹ * (z - a * z⁻¹))
    (g' := fun z => ε * q ^ 2 * (2 * b)⁻¹ * ((z ^ 2 + a) * (z ^ 2)⁻¹)) ?_ ?_
  · filter_upwards [P1, P2] with v h1 h2
    generalize ((a + b * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 2 = z at *
    refine ⟨((((hasDerivAt_id' _).fun_sub ((hasDerivAt_inv h1).const_mul a)).const_mul _).const_add 1).congr_deriv ?_,
      mul_ne_zero (mul_ne_zero (mul_ne_zero ε0 (pow_ne_zero 2 q0)) (inv_ne_zero (mul_ne_zero two_ne_zero b0)))
        (mul_ne_zero h2 (inv_ne_zero (pow_ne_zero 2 h1)))⟩
    field_simp
    ring
  · filter_upwards [nhdsWithin_le_nhds hu] with v hv
    have w0 := (complex_fourth_root_of_quadratic hv).1
    have w4 := complex_fourth_root_pow_four (a + b * v ^ 2)
    generalize (a + b * v ^ 2) ^ (4⁻¹ : ℂ) = w at *
    rw [mul_pow, inv_pow, mul_pow r, hr]
    field_simp
    linear_combination -ε * q ^ 2 * w4

end OSR.Toolkit
