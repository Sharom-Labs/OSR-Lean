module

public import OSR.Heads.EllipticF
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # A real elliptic form on both exterior components of a quartic

For `q, b > 0`, put `y = q/x` on `b (x⁴ - q⁴) > 0`. Then `|y| < 1`
and the elliptic parameter `-1` gives the factorization
`1 - y⁴ = (1 - y²) (1 + y²)`. The derivative of `y` involves `x²`,
so the same primitive works on both exterior components, with no sign case.
-/

namespace OSR.Toolkit

open Heads

/-- The reciprocal change of variable stays strictly inside the real arcsine domain. -/
theorem reciprocal_quartic_arcsin_domain {q t : ℝ} (ht : q ^ 4 < t ^ 4) :
    0 < 1 - (q / t) ^ 2 := by
  have hs : q ^ 2 < t ^ 2 := by
    by_contra! h
    have := pow_le_pow_left₀ (sq_nonneg t) h 2
    nlinarith only [this, ht]
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at hs; exact (not_lt_of_ge (sq_nonneg q)) hs
  rw [div_pow, sub_pos, div_lt_iff₀ (sq_pos_of_ne_zero ht0), one_mul]
  exact hs

/-- The real reciprocal-quartic form and its derivative, with no restriction beyond the
positive radicand. -/
theorem hasDerivAt_reciprocal_quartic_ellipticF {q b t : ℝ} (hq : 0 < q) (hb : 0 < b)
    (ht : q ^ 4 < t ^ 4) :
    HasDerivAt (fun x => -(q * √b)⁻¹ * realEllipticF (Real.arcsin (q / x)) (-1))
      (√(b * (t ^ 4 - q ^ 4)))⁻¹ t := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    norm_num at ht
    exact (not_lt_of_ge (pow_nonneg hq.le 4)) ht
  have hy := reciprocal_quartic_arcsin_domain ht
  have bounds := neg_one_le_and_le_one_of_sq_eq (rfl : (q / t) ^ 2 = (q / t) ^ 2) hy.le
  have hd : RealEllipticDomain (Real.arcsin (q / t)) (-1) :=
    realEllipticDomain_of_lt_one (by norm_num) _
  have hw : HasDerivAt (fun x => q / x) (-(t ^ 2)⁻¹ * q) t := by
    simpa only [div_eq_mul_inv, mul_comm q] using (hasDerivAt_inv ht0).const_mul q
  have da := hasDerivAt_arcsin_of_sq hw rfl hy
  have hS : 1 - (-1) * Real.sin (Real.arcsin (q / t)) ^ 2 = 1 + (q / t) ^ 2 := by
    rw [Real.sin_arcsin bounds.1 bounds.2]
    ring
  refine ((hasDerivAt_realEllipticF_comp (g := fun x => Real.arcsin (q / x)) hd da hS).const_mul (-(q * √b)⁻¹)).congr_deriv ?_
  have hp : 0 < 1 + (q / t) ^ 2 := by positivity
  have he : b * (t ^ 4 - q ^ 4) = b * (t ^ 2)^2 * ((1 - (q / t)^2) * (1 + (q / t)^2)) := by
    field_simp
    ring
  rw [he, Real.sqrt_mul (by positivity), Real.sqrt_mul hb.le, Real.sqrt_sq (sq_nonneg t),
    Real.sqrt_mul hy.le]
  field_simp [hq.ne', ht0, (Real.sqrt_pos.2 hb).ne', (Real.sqrt_pos.2 hy).ne', (Real.sqrt_pos.2 hp).ne']

end OSR.Toolkit
