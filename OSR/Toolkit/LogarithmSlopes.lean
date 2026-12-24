module

public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.FactorSlope
public import OSR.Toolkit.LogAbs

@[expose] public section

/-! # Slopes of the arguments of the logarithms in sections 7.3.3 and 7.3.4

`SlopeAt f l t` says that `f t ≠ 0` and that `l` is `f'/f` at `t`, so `ln f` has the derivative `l`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `ln(v)` of core v2 over ℂ, off its cut. -/
theorem LogOn.offCut (E : Ext ℂ) : LogOn (Interp.complex.withExt E).ln (· ∈ Complex.slitPlane) := LogOn.offLog E

theorem lnDefined_offCut (E : Ext ℂ) {u : ℂ} (h : u ∈ Complex.slitPlane) : (Interp.complex.withExt E).lnDefined u :=
  Complex.slitPlane_ne_zero h

theorem two_mul_inv_mem {z : ℂ} (h : z ∈ Complex.slitPlane) : 2 * z⁻¹ ∈ Complex.slitPlane := by
  have h0 := Complex.slitPlane_ne_zero h
  have h1 := Complex.normSq_pos.2 h0
  rcases h with h | h
  · refine .inl ?_
    have : (2 * z⁻¹).re = 2 * (z.re / Complex.normSq z) := by simp [Complex.mul_re, Complex.inv_re]
    rw [this]
    positivity
  · refine .inr ?_
    have : (2 * z⁻¹).im = 2 * (-z.im / Complex.normSq z) := by simp [Complex.mul_im, Complex.inv_im]
    rw [this]
    exact mul_ne_zero two_ne_zero (div_ne_zero (neg_ne_zero.2 h) h1.ne')

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem LogOn.slope {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : LogOn g S) {f : 𝕜 → 𝕜} {l t : 𝕜} (hf : SlopeAt f l t) (h : S (f t)) :
    HasDerivAt (fun v => g (f v)) l t :=
  (G.comp hf.2 h).congr_deriv (by have := hf.1; field_simp)

theorem SlopeAt.moves {f : 𝕜 → 𝕜} {l t : 𝕜} (hf : SlopeAt f l t) (hl : ¬l = 0) :
    HasDerivAt f (f t * l) t ∧ f t * l ≠ 0 := ⟨hf.2, mul_ne_zero hf.1 hl⟩

theorem slope_affine {d e t : 𝕜} (h : ¬d + e * t = 0) : SlopeAt (fun v => d + e * v) (e * (d + e * t)⁻¹) t :=
  .of_deriv (by simpa using ((hasDerivAt_id' t).const_mul e).const_add d) h

theorem slope_one_add_ratio {d e t : 𝕜} (d0 : ¬d = 0) (h : ¬d + e * t = 0) :
    SlopeAt (fun v => 1 + e * v * d⁻¹) (e * (d + e * t)⁻¹) t :=
  (((slope_affine h).mul (.const (inv_ne_zero d0) t)).congr (.of_forall fun v => by field_simp)).congr_slope (add_zero _)

theorem slope_two_over [CharZero 𝕜] {d e t : 𝕜} (d0 : ¬d = 0) (h : ¬d + e * t = 0) :
    SlopeAt (fun v => 2 * (1 + e * v * d⁻¹)⁻¹) (-(e * (d + e * t)⁻¹)) t :=
  ((SlopeAt.const two_ne_zero t).mul (slope_one_add_ratio d0 h).inv).congr_slope (zero_add _)

theorem slope_two_sub [CharZero 𝕜] {d e t : 𝕜} (d0 : ¬d = 0) (e0 : ¬e = 0) (t0 : ¬t = 0) (h : ¬d + e * t = 0) :
    SlopeAt (fun v => 2 + -1 * 2 * (1 + e * v * d⁻¹)⁻¹) (d * (t * (d + e * t))⁻¹) t := by
  have h1 : SlopeAt (fun v : 𝕜 => v) t⁻¹ t := ⟨t0, (hasDerivAt_id' t).congr_deriv (by field_simp)⟩
  have h2 := ((SlopeAt.const (mul_ne_zero (mul_ne_zero two_ne_zero e0) (inv_ne_zero d0)) t).mul h1).mul
    (slope_one_add_ratio d0 h).inv
  refine (h2.congr ?_).congr_slope ?_
  · have hc : ContinuousAt (fun v => 1 + e * v * d⁻¹) t := (slope_one_add_ratio d0 h).2.continuousAt
    filter_upwards [hc.eventually_ne (slope_one_add_ratio d0 h).1] with v hv
    have hv' : ¬d + e * v = 0 := fun h => hv (by field_simp; rw [mul_zero]; exact h)
    field_simp
    ring
  · clear h1 h2
    generalize hD : d + e * t = D at h ⊢
    rw [show d = D - e * t by rw [← hD]; ring]
    field_simp
    ring

theorem slope_two_over_linear [CharZero 𝕜] {c t : 𝕜} (h : ¬1 + c * t = 0) :
    SlopeAt (fun v => 2 * (1 + c * v)⁻¹) (-(c * (1 + c * t)⁻¹)) t :=
  ((SlopeAt.const two_ne_zero t).mul (slope_affine h).inv).congr_slope (zero_add _)

theorem slope_moebius [CharZero 𝕜] {c d e t : 𝕜} (c0 : ¬c = 0) (k0 : ¬c * d + e = 0) (h : ¬1 + c * t = 0) (h' : ¬d + e * t = 0) :
    SlopeAt (fun v => 2 * c * (d + e * v) * ((c * d + e) * (1 + c * v))⁻¹) (e * (d + e * t)⁻¹ + -(c * (1 + c * t)⁻¹)) t :=
  (((SlopeAt.const (mul_ne_zero two_ne_zero c0) t).mul (slope_affine h')).mul
    ((SlopeAt.const k0 t).mul (slope_affine h)).inv).congr_slope (by ring)

theorem slope_moebius_ne {c d e t : 𝕜} (k0 : ¬c * d + -e = 0) (h : ¬1 + c * t = 0) (h' : ¬d + e * t = 0) :
    ¬e * (d + e * t)⁻¹ + -(c * (1 + c * t)⁻¹) = 0 := fun h0 => k0 (by
  have h1 : (e * (d + e * t)⁻¹ + -(c * (1 + c * t)⁻¹)) * ((d + e * t) * (1 + c * t)) = e * (1 + c * t) - c * (d + e * t) := by
    rw [add_mul, mul_assoc, inv_mul_cancel_left₀ h', neg_mul, mul_assoc c, mul_comm (d + e * t), inv_mul_cancel_left₀ h, sub_eq_add_neg]
  rw [h0, zero_mul] at h1
  linear_combination h1)

end OSR.Toolkit
