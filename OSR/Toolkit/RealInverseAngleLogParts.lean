module

public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.Toolkit

@[expose] public section

/-! # Integration by parts with an inverse angle and a logarithmic kernel -/

namespace OSR.Toolkit
open OSR.FractionalPower

theorem hasDerivAt_scaled_arctan (c t : ℝ) :
    HasDerivAt (fun v => Real.arctan (c * v)) (c / (1+(c*t)^2)) t := by
  have ht := (hasDerivAt_id' t).const_mul c
  exact ((Real.hasDerivAt_arctan (c*t)).comp t ht).congr_deriv (by simp [div_eq_mul_inv, mul_comm])

theorem hasDerivAt_scaled_arccot {c t : ℝ} (h : c*t ≠ 0) :
    HasDerivAt (fun v => Real.arctan ((c * v)⁻¹)) (-c / (1+(c*t)^2)) t := by
  have ht := (hasDerivAt_id' t).const_mul c
  have dk := ((Real.hasDerivAt_arctan ((c*t)⁻¹)).comp t (ht.inv h))
  refine dk.congr_deriv ?_
  simp only [Function.comp_def, mul_one]
  generalize c * t = z at h ⊢
  have h1 : (1 + (z⁻¹)^2) ≠ 0 := by positivity
  have h2 : (1 + z^2) ≠ 0 := by positivity
  field_simp [h, h1, h2]
  field_simp [h]
  ring

theorem inverse_angle_log_parts {F D Φ : ℝ → ℝ} {t k q C : ℝ}
    (hF : HasDerivAt F (C * q) t) (hD : HasDerivAt D k t)
    (hd : D t ≠ 0) (hk : k ≠ 0) (hI : HasDerivAt Φ (q * Real.log (D t)) t) :
    HasDerivAt (fun v => (F v * Real.log (D v) - C * Φ v) / k) (F t * (D t)⁻¹) t := by
  refine (((hF.fun_mul (hD.log hd)).fun_sub (hI.const_mul C)).div_const k).congr_deriv ?_
  field_simp [hk, hd]
  ring

theorem hasDerivAt_real_angle_power {U : ℝ → ℝ} {t p C K : ℝ}
    (hU : HasDerivAt U (C / K) t) (hu : RealPowerIsDefined (U t) p) :
    HasDerivAt (fun v => U v ^ p) ((p * C) * (U t ^ (p-1) / K)) t := by
  have hP := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := U) hu hU
  have he : U t ^ (p-1) = U t ^ p * (U t)⁻¹ := by
    simpa [PowerExtension.real, sub_eq_add_neg] using PowerDerivativeLaws.real.pow_add_int (U t) p (-1) hu.ne_zero
  refine hP.congr_deriv ?_
  simp only [PowerExtension.real]
  rw [he]
  ring

end OSR.Toolkit
