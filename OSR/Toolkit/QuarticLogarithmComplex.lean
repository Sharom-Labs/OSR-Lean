module

public import OSR.Interp
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.QuarticLogarithmAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.InverseFunctions
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # The two complex logarithm charts of the normalized quartic -/

namespace OSR.Toolkit

open OSR OSR.FractionalPower

/-- A square root of a constant coefficient. The logarithm in this definition
is evaluated only at the constant, so its cut adds no restriction in `x`. -/
def quarticLogConstantRoot (e : ℂ) : ℂ := Complex.exp (Complex.log e / 2)

theorem quarticLogConstantRoot_ne_zero (e : ℂ) : quarticLogConstantRoot e ≠ 0 :=
  Complex.exp_ne_zero _

theorem quarticLogConstantRoot_sq {e : ℂ} (he : e ≠ 0) : quarticLogConstantRoot e ^ 2 = e := by
  rw [quarticLogConstantRoot, pow_two, ← Complex.exp_add, show Complex.log e / 2 + Complex.log e / 2 = Complex.log e by ring, Complex.exp_log he]

/-- The radicand in the original variable. -/
def quarticLogRadicand (k r x : ℂ) : ℂ := k ^ 2 * quarticLogQ (x / r)

/-- The factor of constant norm, using the integrand's own square root. -/
def quarticLogFactor (k r x : ℂ) : ℂ :=
  quarticLogA (x / r) + quarticLogB (x / r) * (ComplexFunctions.sqrt (quarticLogRadicand k r x) / k)

theorem quarticLogFactor_ne_zero {k r x : ℂ} (hk : k ≠ 0) : quarticLogFactor k r x ≠ 0 := by
  have hs := Complex.cpow_ofNat_inv_pow (quarticLogRadicand k r x) 2
  change ComplexFunctions.sqrt (quarticLogRadicand k r x) ^ 2 = _ at hs
  have hq : (ComplexFunctions.sqrt (quarticLogRadicand k r x) / k) ^ 2 = quarticLogQ (x / r) := by
    rw [div_pow, hs, quarticLogRadicand, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hk)]
  have hn := quartic_log_norm (x / r)
  rw [← hq] at hn
  intro h
  have hm : quarticLogFactor k r x * (quarticLogA (x / r) - quarticLogB (x / r) *
      (ComplexFunctions.sqrt (quarticLogRadicand k r x) / k)) = 143327232 := by
    unfold quarticLogFactor
    linear_combination hn
  rw [h, zero_mul] at hm
  norm_num at hm

theorem hasDerivAt_quarticLogFactor {k r x : ℂ} (hk : k ≠ 0) (hr : r ≠ 0)
    (hx : quarticLogRadicand k r x ∈ Complex.slitPlane) :
    HasDerivAt (quarticLogFactor k r) (8 * k * (x / r) / (r * ComplexFunctions.sqrt (quarticLogRadicand k r x)) *
      quarticLogFactor k r x) x := by
  let t := x / r
  let S := ComplexFunctions.sqrt (quarticLogRadicand k r x)
  have hS : S ≠ 0 := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hx)
  have hSq : S ^ 2 = k ^ 2 * quarticLogQ t := Complex.cpow_ofNat_inv_pow (quarticLogRadicand k r x) 2
  have dt := (hasDerivAt_id' x).div_const r
  have dq := ((deriv_quarticLogQ t).comp x dt).const_mul (k ^ 2)
  have droot := ((InverseFunctionDerivativeLaws.complex.root _ (by exact ⟨intValue_complex_two, Or.inl hx⟩)
    (Complex.slitPlane_ne_zero hx)).comp x dq)
  have da := (deriv_quarticLogA t).comp x dt
  have db := (deriv_quarticLogB t).comp x dt
  have d := da.fun_add (db.fun_mul (droot.div_const k))
  refine d.congr_deriv ?_
  change 8 * t * quarticLogB t * (1 / r) + (quarticLogB' t * (1 / r) * (S / k) +
    quarticLogB t * (((2 : ℂ)⁻¹ * S⁻¹) * (k ^ 2 * (quarticLogQ' t * (1 / r))) / k)) =
      8 * k * t / (r * S) * (quarticLogA t + quarticLogB t * (S / k))
  field_simp
  linear_combination 2 * quarticLogB' t * hSq + k ^ 2 * quartic_log_differential t

theorem hasDerivAt_quartic_log_complex {k r σ x : ℂ} (hk : k ≠ 0) (hr : r ≠ 0)
    (hx : quarticLogRadicand k r x ∈ Complex.slitPlane) (hL : σ * quarticLogFactor k r x ∈ Complex.slitPlane) :
    HasDerivAt (fun w => r ^ 2 * Complex.log (σ * quarticLogFactor k r w) / (8 * k))
      (x / ComplexFunctions.sqrt (quarticLogRadicand k r x)) x := by
  have hL0 := Complex.slitPlane_ne_zero hL
  have d := (((hasDerivAt_quarticLogFactor hk hr hx).const_mul σ).clog hL).const_mul (r ^ 2) |>.div_const (8 * k)
  refine d.congr_deriv ?_
  have hσ : σ ≠ 0 := fun h => hL0 (by simp [h])
  have hF := quarticLogFactor_ne_zero (r := r) (x := x) hk
  have hS := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hx)
  field_simp

end OSR.Toolkit
