module

public import OSR.Heads.EllipticE
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # The real exterior of a quartic with one positive root in `x²`

On `r² < x²` with `r,s,c > 0`, the reciprocal coordinate `r/x`
puts both exterior components inside the arcsine domain.
-/

namespace OSR.Toolkit

open OSR.Heads

variable {r s c t : ℝ}

private theorem reciprocal_amplitude_factors (hr : 0 < r) (hc : 0 < c) (ht : r ^ 2 < t ^ 2) :
    let u := r / t
    let m := -(s / r) ^ 2
    let A := c * ((t ^ 2 - r ^ 2) * (t ^ 2 + s ^ 2))
    t ≠ 0 ∧ 0 < 1 - u ^ 2 ∧ 0 < 1 - m * u ^ 2 ∧
      √A = √c * t ^ 2 * (√(1 - u ^ 2) * √(1 - m * u ^ 2)) := by
  dsimp
  have ht0 : t ≠ 0 := by rintro rfl; nlinarith
  have h1 : 0 < 1 - (r / t) ^ 2 := by
    rw [div_pow, sub_pos, div_lt_iff₀ (sq_pos_of_ne_zero ht0), one_mul]
    exact ht
  have he : 1 - -(s / r) ^ 2 * (r / t) ^ 2 = 1 + (s / t) ^ 2 := by
    field_simp [hr.ne', ht0]; ring
  have h2 : 0 < 1 - -(s / r) ^ 2 * (r / t) ^ 2 := he ▸ (by positivity : 0 < 1 + (s / t) ^ 2)
  refine ⟨ht0, h1, h2, ?_⟩
  have ea : c * ((t ^ 2 - r ^ 2) * (t ^ 2 + s ^ 2)) =
      c * (t ^ 2) ^ 2 * ((1 - (r / t) ^ 2) * (1 - -(s / r) ^ 2 * (r / t) ^ 2)) := by
    rw [he]; field_simp [ht0]
  rw [ea, Real.sqrt_mul (by positivity), Real.sqrt_mul hc.le, Real.sqrt_sq (sq_nonneg _), Real.sqrt_mul h1.le]

/-- The discriminant factorization used to put `a + b x² + c x⁴` in exterior form. -/
theorem exterior_quartic_parameters {a b c D : ℝ} (ha : a < 0) (hc : 0 < c)
    (hD : 0 < D) (hd : D ^ 2 = b ^ 2 - 4 * a * c) :
    let r := √((D - b) / (2 * c))
    let s := √((D + b) / (2 * c))
    0 < r ∧ 0 < s ∧ (∀ x : ℝ, a + b * x ^ 2 + c * x ^ 4 = c * ((x ^ 2 - r ^ 2) * (x ^ 2 + s ^ 2))) := by
  dsimp
  have hh : b ^ 2 < D ^ 2 := by nlinarith [mul_neg_of_neg_of_pos ha hc]
  have hp : -D < b ∧ b < D := by constructor <;> nlinarith
  have h1 : 0 < (D - b) / (2 * c) := div_pos (sub_pos.2 hp.2) (by positivity)
  have h2 : 0 < (D + b) / (2 * c) := div_pos (by linarith) (by positivity)
  refine ⟨Real.sqrt_pos.2 h1, Real.sqrt_pos.2 h2, fun x => ?_⟩
  rw [Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
  field_simp [hc.ne']; linear_combination hd

/-- The inverse square root on either exterior component. -/
theorem hasDerivAt_exterior_quartic_ellipticF (hr : 0 < r) (hc : 0 < c) (ht : r ^ 2 < t ^ 2) :
    RealEllipticDomain (Real.arcsin (r / t)) (-(s / r) ^ 2) ∧
      HasDerivAt (fun x => -(r * √c)⁻¹ * realEllipticF (Real.arcsin (r / x)) (-(s / r) ^ 2))
        (√(c * ((t ^ 2 - r ^ 2) * (t ^ 2 + s ^ 2))))⁻¹ t := by
  obtain ⟨ht0, h1, h2, hA⟩ := reciprocal_amplitude_factors (s := s) hr hc ht
  have hb := neg_one_le_and_le_one_of_sq_eq (rfl : (r / t) ^ 2 = (r / t) ^ 2) h1.le
  have hd := realEllipticDomain_arcsin hb.1 hb.2 h2
  have du : HasDerivAt (fun x => r / x) (-(t ^ 2)⁻¹ * r) t := by
    simpa only [div_eq_mul_inv, mul_comm r] using (hasDerivAt_inv ht0).const_mul r
  have da := hasDerivAt_arcsin_of_sq du rfl h1
  have he : 1 - -(s / r) ^ 2 * Real.sin (Real.arcsin (r / t)) ^ 2 = 1 - -(s / r) ^ 2 * (r / t) ^ 2 := by
    rw [Real.sin_arcsin hb.1 hb.2]
  refine ⟨hd, ((hasDerivAt_realEllipticF_comp (g := fun x => Real.arcsin (r / x)) hd da he).const_mul (-(r * √c)⁻¹)).congr_deriv ?_⟩
  rw [hA]
  field_simp [hr.ne', ht0, (Real.sqrt_pos.2 hc).ne', (Real.sqrt_pos.2 h1).ne', (Real.sqrt_pos.2 h2).ne']

/-- Multiplication by `x²-r²` changes the primitive to a rational term and `EllipticE`. -/
theorem hasDerivAt_exterior_quartic_ellipticE (hr : 0 < r) (hc : 0 < c) (ht : r ^ 2 < t ^ 2) :
    RealEllipticEDomain (Real.arcsin (r / t)) (-(s / r) ^ 2) ∧
      HasDerivAt (fun x => √(c * ((x ^ 2 - r ^ 2) * (x ^ 2 + s ^ 2))) / (c * x) +
        r / √c * realEllipticE (Real.arcsin (r / x)) (-(s / r) ^ 2))
        ((t ^ 2 - r ^ 2) / √(c * ((t ^ 2 - r ^ 2) * (t ^ 2 + s ^ 2)))) t := by
  obtain ⟨ht0, h1, h2, hA⟩ := reciprocal_amplitude_factors (s := s) hr hc ht
  have hb := neg_one_le_and_le_one_of_sq_eq (rfl : (r / t) ^ 2 = (r / t) ^ 2) h1.le
  have hd : RealEllipticEDomain (Real.arcsin (r / t)) (-(s / r) ^ 2) := Or.inr (realEllipticDomain_arcsin hb.1 hb.2 h2)
  have du : HasDerivAt (fun x => r / x) (-(t ^ 2)⁻¹ * r) t := by
    simpa only [div_eq_mul_inv, mul_comm r] using (hasDerivAt_inv ht0).const_mul r
  have da := hasDerivAt_arcsin_of_sq du rfl h1
  have he : 1 - -(s / r) ^ 2 * Real.sin (Real.arcsin (r / t)) ^ 2 = 1 - -(s / r) ^ 2 * (r / t) ^ 2 := by
    rw [Real.sin_arcsin hb.1 hb.2]
  have dE := (hasDerivAt_realEllipticE_comp (g := fun x => Real.arcsin (r / x)) da he).const_mul (r / √c)
  have hpos : 0 < c * ((t ^ 2 - r ^ 2) * (t ^ 2 + s ^ 2)) := by
    exact mul_pos hc (mul_pos (sub_pos.2 ht) (by positivity))
  have ds := ((((hasDerivAt_id' t).fun_pow 2).sub_const (r ^ 2)).fun_mul
    (((hasDerivAt_id' t).fun_pow 2).add_const (s ^ 2))).const_mul c
  have dr := ((Real.hasDerivAt_sqrt hpos.ne').comp t ds).div ((hasDerivAt_id' t).const_mul c) (mul_ne_zero hc.ne' ht0)
  refine ⟨hd, (dr.fun_add dE).congr_deriv ?_⟩
  dsimp only [Function.comp_apply]
  have hz := Real.sq_sqrt hpos.le
  have hz0 := (Real.sqrt_pos.2 hpos).ne'
  generalize √(c * ((t ^ 2 - r ^ 2) * (t ^ 2 + s ^ 2))) = z at *
  have he2 : 1 - -(s / r) ^ 2 * (r / t) ^ 2 = 1 + (s / t) ^ 2 := by field_simp [hr.ne', ht0]; ring
  have hv := Real.sq_sqrt h2.le
  apply (mul_right_cancel₀ hz0)
  rw [add_mul]
  have d1 : (1 / (2 * z) * (c * (2 * t ^ (2 - 1) * 1 * (t ^ 2 + s ^ 2) + (t ^ 2 - r ^ 2) * (2 * t ^ (2 - 1) * 1))) * (c * t) - z * (c * 1)) / (c * t) ^ 2 * z = t ^ 2 + r ^ 2 * s ^ 2 / t ^ 2 := by
    norm_num
    field_simp [hc.ne', ht0, hz0]; linear_combination -hz
  have d2 : r / √c * (√(1 - -(s / r) ^ 2 * (r / t) ^ 2) * ((√(1 - (r / t) ^ 2))⁻¹ * (-(t ^ 2)⁻¹ * r))) * z =
      -(r ^ 2 * (1 + (s / t) ^ 2)) := by
    rw [hA]
    generalize √(1 - -(s / r) ^ 2 * (r / t) ^ 2) = w at *
    field_simp [ht0, (Real.sqrt_pos.2 hc).ne', (Real.sqrt_pos.2 h1).ne']
    rw [hv, he2]
    field_simp
  simp only [Nat.cast_ofNat] at *
  rw [d1, d2, div_mul_cancel₀ _ hz0]
  ring

end OSR.Toolkit
