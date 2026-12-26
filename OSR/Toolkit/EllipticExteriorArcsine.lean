module

public import OSR.Heads.EllipticE
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # A real exterior arcsine coordinate for an even quartic

For a quartic `C (p x² − 1) (1 − r x²)` with `C, p > 0` and `r < p`, use a signed
arcsine argument `√(p x² − 1)/(√(p − r) x)` wherever the two factors are positive.
The argument works whether the exterior components are bounded (`r > 0`) or not.
-/

namespace OSR.Toolkit

open OSR.Heads

/-- The exterior coordinate gives real primitives for the zeroth and inverse quadratic moments. -/
theorem hasDerivAt_elliptic_exterior_arcsine {C p r t : ℝ} (hC : 0 < C) (hp : 0 < p) (hrp : r < p)
    (ht : 1 < p * t ^ 2) (hu : 0 < 1 - r * t ^ 2) :
    let A := fun x : ℝ => C * ((p * x ^ 2 - 1) * (1 - r * x ^ 2))
    let w := fun x : ℝ => √(p * x ^ 2 - 1) / (√(p - r) * x)
    let φ := fun x => Real.arcsin (w x)
    let m := (p - r) / p
    (-1 ≤ w t ∧ w t ≤ 1) ∧ RealEllipticDomain (φ t) m ∧
    HasDerivAt (fun x => (√p * √C)⁻¹ * realEllipticF (φ x) m) (√(A t))⁻¹ t ∧
    HasDerivAt (fun x => (√p / √C) * realEllipticE (φ x) m) (1 / (t ^ 2 * √(A t))) t := by
  let A := fun x : ℝ => C * ((p * x ^ 2 - 1) * (1 - r * x ^ 2))
  let g := p - r
  let w := fun x : ℝ => √(p * x ^ 2 - 1) / (√g * x)
  let φ := fun x => Real.arcsin (w x)
  let m := g / p
  have hg : 0 < g := sub_pos.2 hrp
  have hp' := (Real.sqrt_pos.2 hp).ne'
  have hg' := (Real.sqrt_pos.2 hg).ne'
  have hC' := (Real.sqrt_pos.2 hC).ne'
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht
  have ht2 := sq_pos_of_ne_zero ht0
  have hR : 0 < p * t ^ 2 - 1 := sub_pos.2 ht
  have hR' := (Real.sqrt_pos.2 hR).ne'
  have hU' := (Real.sqrt_pos.2 hu).ne'
  have hw2 : w t ^ 2 = (p * t ^ 2 - 1) / (g * t ^ 2) := by
    dsimp only [w]
    rw [div_pow, mul_pow, Real.sq_sqrt hg.le, Real.sq_sqrt hR.le]
  have h1 : 1 - w t ^ 2 = (1 - r * t ^ 2) / (g * t ^ 2) := by
    rw [hw2]; field_simp [hg.ne', ht0]; dsimp only [g]; ring
  have h2 : 1 - m * w t ^ 2 = (p * t ^ 2)⁻¹ := by
    rw [hw2]; dsimp only [m]; field_simp [hp.ne', hg.ne', ht0]; ring
  have hv : 0 < 1 - w t ^ 2 := h1 ▸ div_pos hu (mul_pos hg ht2)
  have hv' : 0 < 1 - m * w t ^ 2 := h2 ▸ inv_pos.2 (mul_pos hp ht2)
  have bounds := neg_one_le_and_le_one_of_sq_eq (rfl : w t ^ 2 = w t ^ 2) hv.le
  have hd := realEllipticDomain_arcsin bounds.1 bounds.2 hv'
  have hs : 1 - m * Real.sin (φ t) ^ 2 = (p * t ^ 2)⁻¹ := by
    change 1 - m * Real.sin (Real.arcsin (w t)) ^ 2 = _
    rw [Real.sin_arcsin bounds.1 bounds.2, h2]
  have dI := hasDerivAt_id' t
  have dR := ((dI.fun_pow 2).const_mul p).sub_const 1
  have dS := dR.sqrt hR.ne'
  have dw : HasDerivAt w (1 / (√g * t ^ 2 * √(p * t ^ 2 - 1))) t := by
    refine (dS.div (dI.const_mul √g) (mul_ne_zero hg' ht0)).congr_deriv ?_
    have hS2 := Real.sq_sqrt hR.le
    generalize √(p * t ^ 2 - 1) = S at *
    field_simp [hg', ht0, hR']
    rw [hS2]
    ring
  have da : HasDerivAt φ ((√(1 - w t ^ 2))⁻¹ * (1 / (√g * t ^ 2 * √(p * t ^ 2 - 1)))) t := by
    simpa only [mul_zero, zero_add] using hasDerivAt_arcsin_of_sq dw rfl hv
  have dF := (hasDerivAt_realEllipticF_comp (g := φ) hd da hs).const_mul ((√p * √C)⁻¹)
  have dE := (hasDerivAt_realEllipticE_comp da hs).const_mul (√p / √C)
  have hS1 : √(1 - w t ^ 2) = √(1 - r * t ^ 2) / (√g * |t|) := by
    rw [h1, Real.sqrt_div hu.le, Real.sqrt_mul hg.le, Real.sqrt_sq_eq_abs]
  have hS2 : √((p * t ^ 2)⁻¹) = (√p * |t|)⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_mul hp.le, Real.sqrt_sq_eq_abs]
  have hAS : √(A t) = √C * (√(p * t ^ 2 - 1) * √(1 - r * t ^ 2)) := by
    dsimp only [A]
    rw [Real.sqrt_mul hC.le, Real.sqrt_mul hR.le]
  have hAbs := (abs_pos.2 ht0).ne'
  refine ⟨bounds, hd, dF.congr_deriv ?_, dE.congr_deriv ?_⟩
  all_goals
    rw [hS1, hS2, hAS]
    field_simp [hAbs, hp', hC', hg', hR', hU', ht0]
  rw [sq_abs]

/-- Both linear factors of the normalized exterior quartic are positive wherever their product is positive. -/
theorem exterior_arcsine_quartic_factors {p r t : ℝ} (hrp : r < p)
    (h : 0 < (p * t ^ 2 - 1) * (1 - r * t ^ 2)) : 1 < p * t ^ 2 ∧ 0 < 1 - r * t ^ 2 := by
  rcases mul_pos_iff.mp h with h | h
  · exact ⟨sub_pos.mp h.1, h.2⟩
  · have := mul_le_mul_of_nonneg_right hrp.le (sq_nonneg t)
    linarith only [h.1, h.2, this]

private theorem hasDerivAt_sqrt_quartic_div {a b c t : ℝ} (ht : t ≠ 0)
    (hA : 0 < a + b * t ^ 2 + c * t ^ 4) :
    let A := fun x : ℝ => a + b * x ^ 2 + c * x ^ 4
    HasDerivAt (fun x => √(A x) / x) ((c * t ^ 2 - a / t ^ 2) / √(A t)) t := by
  let A := fun x : ℝ => a + b * x ^ 2 + c * x ^ 4
  have dI := hasDerivAt_id' t
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t :=
    ((((dI.fun_pow 2).const_mul b).const_add a).fun_add ((dI.fun_pow 4).const_mul c)).congr_deriv (by simp; ring)
  have dS := dA.sqrt hA.ne'
  change HasDerivAt (fun x => √(A x) / x) ((c * t ^ 2 - a / t ^ 2) / √(A t)) t
  refine (dS.div dI ht).congr_deriv ?_
  have hs : √(A t) ≠ 0 := (Real.sqrt_pos.2 hA).ne'
  have hss : √(A t) ^ 2 = A t := Real.sq_sqrt hA.le
  generalize √(A t) = s at *
  field_simp [hs, ht]
  rw [hss]
  dsimp only [A]
  ring

/-- Adding the algebraic derivative of `√A/x` replaces the inverse quadratic moment with the quadratic moment. -/
theorem hasDerivAt_elliptic_exterior_arcsine_weighted {a b c d e p r t : ℝ}
    (ha : a < 0) (hc : c ≠ 0) (hp : 0 < p) (hrp : r < p)
    (ht : 1 < p * t ^ 2) (hu : 0 < 1 - r * t ^ 2)
    (hfac : a + b * t ^ 2 + c * t ^ 4 = -a * ((p * t ^ 2 - 1) * (1 - r * t ^ 2))) :
    let A := fun x : ℝ => a + b * x ^ 2 + c * x ^ 4
    let φ := fun x : ℝ => Real.arcsin (√(p * x ^ 2 - 1) / (√(p - r) * x))
    let m := (p - r) / p
    HasDerivAt (fun x => d * ((√p * √(-a))⁻¹ * realEllipticF (φ x) m) +
      e / c * (√(A x) / x + a * ((√p / √(-a)) * realEllipticE (φ x) m)))
      ((d + e * t ^ 2) / √(A t)) t := by
  have hC := neg_pos.2 ha
  obtain ⟨-, -, dF, dE⟩ := hasDerivAt_elliptic_exterior_arcsine hC hp hrp ht hu
  dsimp only at dF dE
  rw [← hfac] at dF dE
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht
  have hA : 0 < a + b * t ^ 2 + c * t ^ 4 := hfac ▸ mul_pos hC (mul_pos (sub_pos.2 ht) hu)
  have dS := hasDerivAt_sqrt_quartic_div ht0 hA
  refine ((dF.const_mul d).add ((dS.add (dE.const_mul a)).const_mul (e / c))).congr_deriv ?_
  have hs := (Real.sqrt_pos.2 hA).ne'
  dsimp only
  field_simp [hc, ht0, hs]
  ring

/-- The two coefficients of the even-quartic factors, in the order for `a < 0`. -/
theorem exterior_arcsine_quartic_parameters {a b c D : ℝ} (ha : a < 0) (hD : 0 < D)
    (hDsq : D ^ 2 = b ^ 2 - 4 * a * c) (hb : (b + D) * a⁻¹ < 0) :
    let p := -(b + D) * (a⁻¹ * 2⁻¹)
    let r := -(b - D) * (a⁻¹ * 2⁻¹)
    0 < p ∧ r < p ∧ ∀ x : ℝ, a + b * x ^ 2 + c * x ^ 4 = -a * ((p * x ^ 2 - 1) * (1 - r * x ^ 2)) := by
  dsimp only
  refine ⟨by linarith only [show 0 < -(b + D) * a⁻¹ by rwa [neg_mul, Right.neg_pos_iff]], ?_, fun x => ?_⟩
  · have h := mul_neg_of_pos_of_neg hD (inv_lt_zero.mpr ha)
    linarith
  · field_simp [ha.ne]
    linear_combination x ^ 4 * hDsq

end OSR.Toolkit
