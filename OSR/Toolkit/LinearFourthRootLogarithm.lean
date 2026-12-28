module

public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexFourthRootQuadratic
import OSR.Toolkit.ComplexLinearFourthRootQuadratic
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.LinearFourthRootQuadratic
import OSR.Toolkit.RealLinearFourthRootQuadratic

/-!
# The antiderivative of `1/((d + e x) (a + c x²)^(1/4))` with one logarithm of a quotient

For `c d² + 2 a e² = 0`, over ℂ off the cuts and over ℝ. With `V = (-1 - c x²/a)^(1/4)` and `y = 1 - c d x/(2 a e) = (d + e x)/d`, the logarithm of
`(y + V² - V)/(y + V² + V)` takes the place of the inverse hyperbolic tangent of `V/(y + V²)`.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Off the cut of `1 - z²`, the quotient `(1 - z)/(1 + z)` is off the cut. -/
theorem one_sub_mul_inv_mem_slitPlane {z : ℂ} (h : 1 + -1 * z ^ 2 ∈ Complex.slitPlane) : (1 - z) * (1 + z)⁻¹ ∈ Complex.slitPlane := by
  by_contra hn
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hn
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (1 - z) * (1 + z)⁻¹ = x := ⟨_, Complex.ext rfl hn.2⟩
  have x0 : x ≤ 0 := by simpa [hx] using hn.1
  have p0 : 1 + z ≠ 0 := fun h0 => Complex.slitPlane_ne_zero h (by linear_combination (1 - z) * h0)
  have e1 : 1 - z = x * (1 + z) := by rw [← hx]; field_simp
  have x1 : (1 + x : ℂ) ≠ 0 := fun h0 => two_ne_zero (α := ℂ) (by linear_combination e1 + (1 + z) * h0)
  have e2 : z = (((1 - x) * (1 + x)⁻¹ : ℝ) : ℂ) := by push_cast; field_simp; linear_combination -e1
  have e3 : 1 + -1 * z ^ 2 = ((x * (1 + (1 - x) * (1 + x)⁻¹) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, ← e2, Complex.ofReal_one]; linear_combination (1 + z) * e1
  rw [e3, Complex.ofReal_mem_slitPlane] at h
  exact absurd h (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg x0 (sq_nonneg _)))

/-- The converse. -/
theorem one_add_neg_one_mul_sq_mem_slitPlane {z : ℂ} (h : (1 - z) * (1 + z)⁻¹ ∈ Complex.slitPlane) : 1 + -1 * z ^ 2 ∈ Complex.slitPlane := by
  by_contra hn
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hn
  obtain ⟨x, hx⟩ : ∃ x : ℝ, 1 + -1 * z ^ 2 = x := ⟨_, Complex.ext rfl hn.2⟩
  have x0 : x ≤ 0 := by have := hn.1; rwa [hx, Complex.ofReal_re] at this
  have e1 : z ^ 2 = ((√(1 - x) : ℝ) : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; linear_combination -hx
  obtain ⟨r, hr, r2⟩ : ∃ r : ℝ, z = r ∧ r ^ 2 = 1 - x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with h | h
    · exact ⟨_, h, Real.sq_sqrt (by linarith)⟩
    · exact ⟨-√(1 - x), by rw [h]; push_cast; ring, by rw [neg_sq, Real.sq_sqrt (by linarith)]⟩
  rw [hr, show (1 - (r : ℂ)) * (1 + (r : ℂ))⁻¹ = (((1 - r) * (1 + r)⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_mem_slitPlane] at h
  have r0 : 1 + r ≠ 0 := fun h0 => by simp [h0] at h
  have := mul_pos h (sq_pos_of_ne_zero r0)
  rw [show (1 - r) * (1 + r)⁻¹ * (1 + r) ^ 2 = 1 - r ^ 2 by field_simp; ring] at this
  linarith

/-- The derivative of the logarithm that replaces the inverse hyperbolic tangent. -/
theorem hasDerivAt_complex_logarithm_of_one_sub_mul_inv (u : ℂ) (h : 1 + -1 * u ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun z => -2⁻¹ * Complex.log ((1 - z) * (1 + z)⁻¹)) (1 + -1 * u ^ 2)⁻¹ u := by
  have f : 1 + -1 * u ^ 2 = (1 - u) * (1 + u) := by ring
  have hs := one_sub_mul_inv_mem_slitPlane h
  have h0 := Complex.slitPlane_ne_zero h
  rw [f] at h0 ⊢
  have h1 := left_ne_zero_of_mul h0
  have h2 := right_ne_zero_of_mul h0
  refine (((((hasDerivAt_id' u).const_sub 1).fun_mul (((hasDerivAt_id' u).const_add 1).fun_inv h2)).clog hs).const_mul (-2⁻¹)).congr_deriv ?_
  field_simp
  ring

/-- If `1 - z²` varies, so does `(1 - z)/(1 + z)`. -/
theorem one_sub_mul_inv_varies {z : ℂ → ℂ} {t : ℂ} (h : HasNonzeroDerivativeNear t fun v => 1 + -1 * z v ^ 2) (hz : ∀ᶠ v in 𝓝[≠] t, DifferentiableAt ℂ z v ∧ 1 + z v ≠ 0) :
    HasNonzeroDerivativeNear t fun v => (1 - z v) * (1 + z v)⁻¹ := by
  obtain ⟨f', hf⟩ := h
  refine ⟨deriv fun v => (1 - z v) * (1 + z v)⁻¹, ?_⟩
  filter_upwards [hf, hz] with v ⟨h1, h2⟩ ⟨dz, h3⟩
  have d1 := ((dz.hasDerivAt.fun_pow 2).const_mul (-1)).const_add 1
  have e := h1.unique d1
  have dA := (dz.hasDerivAt.const_sub 1).fun_mul ((dz.hasDerivAt.const_add 1).fun_inv h3)
  refine ⟨dA.differentiableAt.hasDerivAt, ?_⟩
  rw [dA.deriv]
  have z' : deriv z v ≠ 0 := fun h0 => h2 (by rw [e, h0]; simp)
  rw [show -deriv z v * (1 + z v)⁻¹ + (1 - z v) * (-deriv z v / (1 + z v) ^ 2) = -2 * deriv z v * ((1 + z v) ^ 2)⁻¹ by field_simp; ring]
  exact mul_ne_zero (mul_ne_zero (by norm_num) z') (inv_ne_zero (pow_ne_zero 2 h3))

section normalized
variable {K : Type} [Field K] {a c d e : K}

theorem linear_over_constant [CharZero K] (h : c * d ^ 2 + 2 * a * e ^ 2 = 0) (a0 : a ≠ 0) (e0 : e ≠ 0) (v : K) : d + e * v = d * (1 + -1 * c * d * v * (2 * a * e)⁻¹) := by
  field_simp
  linear_combination v * h

theorem quotient_of_multiples (d0 : d ≠ 0) (y V : K) : d * 1 * V * (1 ^ 2 * (d * y) + d * V ^ 2)⁻¹ = V * (y + V ^ 2)⁻¹ ∧
    d * 1 * V * (1 ^ 2 * (d * y) - d * V ^ 2)⁻¹ = V * (y + -1 * V ^ 2)⁻¹ ∧
    (1 ^ 2 * (d * y) - d * V ^ 2) * (d * 1 * V)⁻¹ = (y + -1 * V ^ 2) * V⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show 1 ^ 2 * (d * y) + d * V ^ 2 = d * (y + V ^ 2) by ring, mul_inv]; field_simp
  · rw [show 1 ^ 2 * (d * y) - d * V ^ 2 = d * (y + -1 * V ^ 2) by ring, mul_inv]; field_simp
  · rw [show 1 ^ 2 * (d * y) - d * V ^ 2 = d * (y + -1 * V ^ 2) by ring, mul_one, mul_inv]; field_simp

theorem quotient_of_sums {y V : K} (n : y + V ^ 2 ≠ 0) : (1 - V * (y + V ^ 2)⁻¹) * (1 + V * (y + V ^ 2)⁻¹)⁻¹ = (y + V ^ 2 + -1 * V) * (y + V ^ 2 + V)⁻¹ := by
  rw [show 1 - V * (y + V ^ 2)⁻¹ = (y + V ^ 2 + -1 * V) * (y + V ^ 2)⁻¹ by field_simp; ring, show 1 + V * (y + V ^ 2)⁻¹ = (y + V ^ 2 + V) * (y + V ^ 2)⁻¹ by field_simp,
    mul_inv, inv_inv]
  field_simp

end normalized

variable {a c d e q t : ℂ}

/-- The denominators have no zeros near a point, and the two listed expressions vary. -/
theorem linear_fourth_root_logarithm_varies (h : c * d ^ 2 + 2 * a * e ^ 2 = 0) (a0 : a ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (e0 : e ≠ 0)
    (hu : ∀ᶠ v in 𝓝 t, -1 + -1 * c * v ^ 2 * a⁻¹ ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝[≠] t, 1 + -1 * c * d * v * (2 * a * e)⁻¹ + -1 * ((-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) ^ 2 ≠ 0 ∧
        1 + -1 * c * d * v * (2 * a * e)⁻¹ + ((-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) ^ 2 + (-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ) ≠ 0) ∧
      HasNonzeroDerivativeNear t (fun v => 1 + ((-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ) *
        (1 + -1 * c * d * v * (2 * a * e)⁻¹ + -1 * ((-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) ^ 2)⁻¹) ^ 2) ∧
      HasNonzeroDerivativeNear t (fun v => (1 + -1 * c * d * v * (2 * a * e)⁻¹ + ((-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) ^ 2 + -1 * (-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) *
        (1 + -1 * c * d * v * (2 * a * e)⁻¹ + ((-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) ^ 2 + (-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ))⁻¹) := by
  have ey := linear_over_constant h a0 e0
  have eu (v : ℂ) : -1 + -1 * c * v ^ 2 * a⁻¹ = -1 + (-1 * c * a⁻¹) * v ^ 2 := by ring
  simp only [eu] at hu ⊢
  have h' : -1 * c * a⁻¹ * d ^ 2 + 2 * -1 * e ^ 2 = 0 := by field_simp; linear_combination -h
  have b0 : -1 * c * a⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero a0)
  have K1 := linear_fourth_root_varies (ε := 1) (q := 1) (by norm_num) (by norm_num) h' b0 d0 e0 one_ne_zero hu
  have K2 := linear_fourth_root_varies (ε := -1) (q := 1) (by norm_num) (by norm_num) h' b0 d0 e0 one_ne_zero hu
  have hw (v : ℂ) (hv : -1 + -1 * c * a⁻¹ * v ^ 2 ∈ Complex.slitPlane) := (complex_fourth_root_of_quadratic hv).1
  have hD (v : ℂ) : DifferentiableAt ℂ (fun v : ℂ => 1 + -1 * c * d * v * (2 * a * e)⁻¹) v := by fun_prop
  generalize hy : (fun v : ℂ => 1 + -1 * c * d * v * (2 * a * e)⁻¹) = y at *
  have hy' (v : ℂ) : 1 + -1 * c * d * v * (2 * a * e)⁻¹ = y v := by rw [← hy]
  simp only [hy'] at ey ⊢
  have dV (v : ℂ) (hv : -1 + -1 * c * a⁻¹ * v ^ 2 ∈ Complex.slitPlane) : DifferentiableAt ℂ (fun v : ℂ => (-1 + -1 * c * a⁻¹ * v ^ 2) ^ (4⁻¹ : ℂ)) v :=
    let ⟨_, _, h, _⟩ := complex_fourth_root_of_quadratic hv
    h.differentiableAt
  generalize hV : (fun v : ℂ => (-1 + -1 * c * a⁻¹ * v ^ 2) ^ (4⁻¹ : ℂ)) = V at *
  have hV' (v : ℂ) : (-1 + -1 * c * a⁻¹ * v ^ 2) ^ (4⁻¹ : ℂ) = V v := by rw [← hV]
  simp only [hV', ey] at K1 K2 hw ⊢
  have n1 : ∀ᶠ v in 𝓝[≠] t, y v + -1 * V v ^ 2 ≠ 0 := K1.1.mono fun v hv h0 => hv (by linear_combination d * h0)
  have n2 : ∀ᶠ v in 𝓝[≠] t, y v + V v ^ 2 ≠ 0 := K2.1.mono fun v hv h0 => hv (by linear_combination d * h0)
  have L0 : ∀ᶠ v in 𝓝[≠] t, d + e * v ≠ 0 := eventually_ne_zero_linear d e0 t
  have n3 : ∀ᶠ v in 𝓝[≠] t, y v + V v ^ 2 + V v ≠ 0 := by
    filter_upwards [L0, nhdsWithin_le_nhds hu] with v L0 hv h0
    have P := linear_fourth_root_squares (a := -1) (q := 1) (w := V v) (t := v) (by norm_num) h' d0 (by rw [← hV', complex_fourth_root_pow_four])
    rw [ey v] at P L0
    refine mul_ne_zero (by norm_num : (1 : ℂ) ^ 8 ≠ 0) (pow_ne_zero 4 L0) (P.symm.trans ?_)
    linear_combination ((1 ^ 2 * (d * y v) - d * V v ^ 2) ^ 2 + (d * 1 * V v) ^ 2) * d ^ 2 * (y v + V v ^ 2 - V v) * h0
  refine ⟨n1.and n3, K1.2.congr fun v => ?_, ?_⟩
  · rw [one_mul (d * _), one_mul (_ ^ 2), (quotient_of_multiples d0 _ _).2.1]
  · have K3 : HasNonzeroDerivativeNear t fun v => 1 + -1 * (V v * (y v + V v ^ 2)⁻¹) ^ 2 := K2.2.congr fun v => by
      rw [neg_one_mul (d * _), sub_neg_eq_add, (quotient_of_multiples d0 _ _).1]
    obtain ⟨f', hf⟩ := one_sub_mul_inv_varies K3 (by
      filter_upwards [nhdsWithin_le_nhds hu, n2, n3] with v hv n2 n3
      refine ⟨(dV v hv).mul (((hD v).add ((dV v hv).pow 2)).inv n2), fun h0 => n3 ?_⟩
      field_simp at h0
      linear_combination h0)
    refine ⟨f', ?_⟩
    filter_upwards [hf, eventually_eventually_nhdsWithin.2 n2, self_mem_nhdsWithin] with v h1 h2 hv
    refine ⟨h1.1.congr_of_eventuallyEq ?_, h1.2⟩
    rw [IsOpen.nhdsWithin_eq isOpen_compl_singleton hv] at h2
    exact h2.mono fun u hu => (quotient_of_sums hu).symm

/-- **The antiderivative**, for `q⁴ = -a`. -/
theorem hasDerivAt_complex_linear_fourth_root_logarithm (h : c * d ^ 2 + 2 * a * e ^ 2 = 0) (a0 : a ≠ 0) (d0 : d ≠ 0) (e0 : e ≠ 0) (q0 : q ≠ 0)
    (hu : -1 + -1 * c * t ^ 2 * a⁻¹ ∈ Complex.slitPlane) (L0 : d + e * t ≠ 0)
    (n1 : 1 + -1 * c * d * t * (2 * a * e)⁻¹ + -1 * ((-1 + -1 * c * t ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) ^ 2 ≠ 0)
    (h1 : 1 + ((-1 + -1 * c * t ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ) * (1 + -1 * c * d * t * (2 * a * e)⁻¹ + -1 * ((-1 + -1 * c * t ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) ^ 2)⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h2 : (1 + -1 * c * d * t * (2 * a * e)⁻¹ + ((-1 + -1 * c * t ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) ^ 2 + -1 * (-1 + -1 * c * t ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) *
        (1 + -1 * c * d * t * (2 * a * e)⁻¹ + ((-1 + -1 * c * t ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) ^ 2 + (-1 + -1 * c * t ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ))⁻¹ ∈ Complex.slitPlane) :
    HasDerivAt (fun v => (2 * q * e)⁻¹ * ComplexFunctions.arctan ((-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ) *
          (1 + -1 * c * d * v * (2 * a * e)⁻¹ + -1 * ((-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) ^ 2)⁻¹) +
        (4 * q * e)⁻¹ * Complex.log ((1 + -1 * c * d * v * (2 * a * e)⁻¹ + ((-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) ^ 2 + -1 * (-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) *
          (1 + -1 * c * d * v * (2 * a * e)⁻¹ + ((-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)) ^ 2 + (-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ))⁻¹))
      ((d + e * t) * (q * (-1 + -1 * c * t ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ)))⁻¹ t := by
  have ey := linear_over_constant h a0 e0
  have eu (v : ℂ) : -1 + -1 * c * v ^ 2 * a⁻¹ = -1 + (-1 * c * a⁻¹) * v ^ 2 := by ring
  simp only [eu] at hu h1 h2 n1 ⊢
  have h' : -1 * c * a⁻¹ * d ^ 2 + 2 * -1 * e ^ 2 = 0 := by field_simp; linear_combination -h
  obtain ⟨w0, W', hW, eW⟩ := complex_fourth_root_of_quadratic hu
  have w4 := complex_fourth_root_pow_four (-1 + -1 * c * a⁻¹ * t ^ 2)
  have cy : ContinuousAt (fun v : ℂ => 1 + -1 * c * d * v * (2 * a * e)⁻¹) t := by fun_prop
  have n2 : 1 + -1 * c * d * t * (2 * a * e)⁻¹ + ((-1 + -1 * c * a⁻¹ * t ^ 2) ^ (4⁻¹ : ℂ)) ^ 2 ≠ 0 := fun h0 => by
    rw [h0, zero_add, zero_add, mul_assoc, mul_inv_cancel₀ w0] at h2
    norm_num [Complex.slitPlane] at h2
  have near := (cy.add (hW.continuousAt.pow 2)).eventually_ne n2
  have D := (hasDerivAt_linear_fourth_root (U := Complex.slitPlane) (a := -1) (q := 1) (W := fun v => (-1 + -1 * c * a⁻¹ * v ^ 2) ^ (4⁻¹ : ℂ)) (by simp [Complex.slitPlane])
    hasDerivAt_complex_arctan_one_add_one_mul_sq hasDerivAt_complex_logarithm_of_one_sub_mul_inv (by norm_num) h' d0 e0 one_ne_zero hW w0 L0 w4 eW
    (by rw [ey]; exact fun h0 => n1 (mul_left_cancel₀ d0 (by linear_combination h0))) (by rw [ey]; exact fun h0 => n2 (mul_left_cancel₀ d0 (by linear_combination h0)))
    (by rw [ey, (quotient_of_multiples d0 _ _).2.1, one_mul]; exact h1)
    (by rw [ey, (quotient_of_multiples d0 _ _).1]; exact one_add_neg_one_mul_sq_mem_slitPlane (by rw [quotient_of_sums n2]; exact h2))).1.const_mul q⁻¹
  refine (D.congr_of_eventuallyEq ?_).congr_deriv (by field_simp)
  filter_upwards [near] with v hv
  change 1 + -1 * c * d * v * (2 * a * e)⁻¹ + ((-1 + -1 * c * a⁻¹ * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 2 ≠ 0 at hv
  rw [ey, (quotient_of_multiples d0 _ _).2.1, (quotient_of_multiples d0 _ _).1, quotient_of_sums hv]
  field_simp
  ring

/-- Over ℝ, with the reciprocal argument of the inverse tangent, the antiderivative holds on the whole domain. -/
theorem hasDerivAt_real_linear_fourth_root_logarithm {a c d e q t : ℝ} (h : c * d ^ 2 + 2 * a * e ^ 2 = 0) (a0 : a ≠ 0) (d0 : d ≠ 0) (e0 : e ≠ 0) (q0 : q ≠ 0)
    (hu : 0 < -1 + -1 * c * t ^ 2 * a⁻¹) (L0 : d + e * t ≠ 0) :
    0 < (-1 + -1 * c * t ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ) ∧
    0 < (1 + -1 * c * d * t * (2 * a * e)⁻¹ + ((-1 + -1 * c * t ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ)) ^ 2 + -1 * (-1 + -1 * c * t ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ)) *
        (1 + -1 * c * d * t * (2 * a * e)⁻¹ + ((-1 + -1 * c * t ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ)) ^ 2 + (-1 + -1 * c * t ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ))⁻¹ ∧
    HasDerivAt (fun v => -1 * (2 * q * e)⁻¹ * Real.arctan ((1 + -1 * c * d * v * (2 * a * e)⁻¹ + -1 * ((-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ)) ^ 2) *
          ((-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ))⁻¹) +
        (4 * q * e)⁻¹ * Real.log ((1 + -1 * c * d * v * (2 * a * e)⁻¹ + ((-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ)) ^ 2 + -1 * (-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ)) *
          (1 + -1 * c * d * v * (2 * a * e)⁻¹ + ((-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ)) ^ 2 + (-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ))⁻¹))
      ((d + e * t) * (q * (-1 + -1 * c * t ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ)))⁻¹ t := by
  have ey := linear_over_constant h a0 e0
  have eu (v : ℝ) : -1 + -1 * c * v ^ 2 * a⁻¹ = -1 + (-1 * c * a⁻¹) * v ^ 2 := by ring
  simp only [eu] at hu ⊢
  have h' : -1 * c * a⁻¹ * d ^ 2 + 2 * -1 * e ^ 2 = 0 := by field_simp; linear_combination -h
  have near : ∀ᶠ v in 𝓝 t, 0 < -1 + -1 * c * a⁻¹ * v ^ 2 ∧ d + e * v ≠ 0 :=
    ((show ContinuousAt (fun v : ℝ => -1 + -1 * c * a⁻¹ * v ^ 2) t by fun_prop).eventually (lt_mem_nhds hu)).and
      ((show ContinuousAt (fun v : ℝ => d + e * v) t by fun_prop).eventually_ne L0)
  have key := fun v (hv : 0 < -1 + -1 * c * a⁻¹ * v ^ 2 ∧ d + e * v ≠ 0) => real_linear_fourth_root (a := -1) (q := 1) (by norm_num) h' d0 e0 one_pos hv.1 hv.2
  have key' : ∀ v, (0 < -1 + -1 * c * a⁻¹ * v ^ 2 ∧ d + e * v ≠ 0) → 0 < (-1 + -1 * c * a⁻¹ * v ^ 2) ^ (4⁻¹ : ℝ) ∧
      1 + -1 * c * d * v * (2 * a * e)⁻¹ + ((-1 + -1 * c * a⁻¹ * v ^ 2) ^ (4⁻¹ : ℝ)) ^ 2 ≠ 0 ∧
      -1 < (-1 + -1 * c * a⁻¹ * v ^ 2) ^ (4⁻¹ : ℝ) * (1 + -1 * c * d * v * (2 * a * e)⁻¹ + ((-1 + -1 * c * a⁻¹ * v ^ 2) ^ (4⁻¹ : ℝ)) ^ 2)⁻¹ ∧
      (-1 + -1 * c * a⁻¹ * v ^ 2) ^ (4⁻¹ : ℝ) * (1 + -1 * c * d * v * (2 * a * e)⁻¹ + ((-1 + -1 * c * a⁻¹ * v ^ 2) ^ (4⁻¹ : ℝ)) ^ 2)⁻¹ < 1 := fun v hv => by
    obtain ⟨k1, k2, k3, -⟩ := key v hv
    rw [ey, (quotient_of_multiples d0 _ _).1] at k3
    rw [ey] at k2
    exact ⟨k1, fun h0 => k2 (by linear_combination d * h0), k3⟩
  obtain ⟨w0, n2, l1, l2⟩ := key' t ⟨hu, L0⟩
  refine ⟨w0, ?_, ?_⟩
  · rw [← quotient_of_sums n2]
    exact mul_pos (by linarith) (inv_pos.2 (by linarith))
  refine (((key t ⟨hu, L0⟩).2.2.2.1.const_mul q⁻¹).congr_of_eventuallyEq ?_).congr_deriv (by field_simp)
  filter_upwards [near] with v hv
  obtain ⟨w0, n2, l1, l2⟩ := key' v hv
  rw [ey, (quotient_of_multiples d0 _ _).2.2, (quotient_of_multiples d0 _ _).1, artanh_eq_half_log_difference _ l1 l2, ← quotient_of_sums n2,
    Real.log_mul (by linarith) (inv_ne_zero (by linarith)), Real.log_inv]
  field_simp
  ring_nf

/-- For real `a < 0`, the quadratic binomial is a positive multiple of the one under the fourth root of the result. -/
theorem quadratic_binomial_eq_positive_mul {v : ℂ} (hi : a.im = 0) (hr : a.re < 0) :
    a + c * v ^ 2 = ((-a.re : ℝ) : ℂ) * (-1 + -1 * c * v ^ 2 * a⁻¹) ∧ -1 * a = ((-a.re : ℝ) : ℂ) := by
  have e : a = (a.re : ℂ) := Complex.ext rfl (by simpa using hi)
  have a0 : a ≠ 0 := fun h => by simp [h] at hr
  have e2 : -1 * a = ((-a.re : ℝ) : ℂ) := by push_cast; rw [← e]; ring
  refine ⟨?_, e2⟩
  rw [← e2]
  field_simp
  ring

theorem quadratic_binomial_mem_slitPlane_iff {v : ℂ} (hi : a.im = 0) (hr : a.re < 0) :
    a + c * v ^ 2 ∈ Complex.slitPlane ↔ -1 + -1 * c * v ^ 2 * a⁻¹ ∈ Complex.slitPlane := by
  rw [(quadratic_binomial_eq_positive_mul hi hr).1]
  have := neg_pos.2 hr
  simp only [Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_pos_iff_of_pos_left this, ne_eq, mul_eq_zero, this.ne', false_or]

theorem fourth_root_quadratic_binomial_eq_mul {v : ℂ} (hi : a.im = 0) (hr : a.re < 0) (h0 : -1 + -1 * c * v ^ 2 * a⁻¹ ≠ 0) :
    (a + c * v ^ 2) ^ (4⁻¹ : ℂ) = (-1 * a) ^ (4⁻¹ : ℂ) * (-1 + -1 * c * v ^ 2 * a⁻¹) ^ (4⁻¹ : ℂ) := by
  obtain ⟨e1, e2⟩ := quadratic_binomial_eq_positive_mul (c := c) (v := v) hi hr
  have r0 := neg_pos.2 hr
  have r1 : ((-a.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 r0.ne'
  rw [e1, e2, Complex.cpow_def_of_ne_zero (mul_ne_zero r1 h0), Complex.cpow_def_of_ne_zero r1, Complex.cpow_def_of_ne_zero h0, Complex.log_ofReal_mul r0 h0, Complex.ofReal_log r0.le,
    ← Complex.exp_add, add_mul]

end OSR.Toolkit
