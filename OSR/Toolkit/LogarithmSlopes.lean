module

public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.FactorSlope

@[expose] public section

/-! # Slopes of the arguments of the logarithms in sections 7.3.3 and 7.3.4

`HasLogarithmicDerivativeAt f l t` says that `f t ≠ 0` and that `l` is `f'/f` at `t`, so `ln f` has the derivative `l`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `ln(v)` of core v2 over ℂ, off its cut. -/
theorem IsLogarithmOn.complex_ln_slitPlane (E : HeadInterpretation ℂ) : IsLogarithmOn (FieldInterpretation.complex.withHeadInterpretation E).ln (· ∈ Complex.slitPlane) := complex_away_from_log_cut E

theorem ln_defined_of_mem_slitPlane (E : HeadInterpretation ℂ) {u : ℂ} (h : u ∈ Complex.slitPlane) : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u :=
  Complex.slitPlane_ne_zero h

theorem two_mul_inv_mem_slitPlane {z : ℂ} (h : z ∈ Complex.slitPlane) : 2 * z⁻¹ ∈ Complex.slitPlane := by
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

theorem IsLogarithmOn.hasDerivAt_comp_of_hasLogarithmicDerivativeAt {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : IsLogarithmOn g S) {f : 𝕜 → 𝕜} {l t : 𝕜} (hf : HasLogarithmicDerivativeAt f l t) (h : S (f t)) :
    HasDerivAt (fun v => g (f v)) l t :=
  (G.comp hf.2 h).congr_deriv (by have := hf.1; field_simp)

theorem HasLogarithmicDerivativeAt.hasDerivAt_and_ne_zero {f : 𝕜 → 𝕜} {l t : 𝕜} (hf : HasLogarithmicDerivativeAt f l t) (hl : ¬l = 0) :
    HasDerivAt f (f t * l) t ∧ f t * l ≠ 0 := ⟨hf.2, mul_ne_zero hf.1 hl⟩

theorem hasLogarithmicDerivativeAt_linear {d e t : 𝕜} (h : ¬d + e * t = 0) : HasLogarithmicDerivativeAt (fun v => d + e * v) (e * (d + e * t)⁻¹) t :=
  .of_deriv (by simpa using ((hasDerivAt_id' t).const_mul e).const_add d) h

theorem hasLogarithmicDerivativeAt_one_add_mul_div {d e t : 𝕜} (d0 : ¬d = 0) (h : ¬d + e * t = 0) :
    HasLogarithmicDerivativeAt (fun v => 1 + e * v * d⁻¹) (e * (d + e * t)⁻¹) t :=
  (((hasLogarithmicDerivativeAt_linear h).mul (.const (inv_ne_zero d0) t)).congr (.of_forall fun v => by field_simp)).congr_logarithmic_derivative (add_zero _)

theorem hasLogarithmicDerivativeAt_two_div_one_add_mul_div [CharZero 𝕜] {d e t : 𝕜} (d0 : ¬d = 0) (h : ¬d + e * t = 0) :
    HasLogarithmicDerivativeAt (fun v => 2 * (1 + e * v * d⁻¹)⁻¹) (-(e * (d + e * t)⁻¹)) t :=
  ((HasLogarithmicDerivativeAt.const two_ne_zero t).mul (hasLogarithmicDerivativeAt_one_add_mul_div d0 h).inv).congr_logarithmic_derivative (zero_add _)

theorem hasLogarithmicDerivativeAt_two_sub_two_div [CharZero 𝕜] {d e t : 𝕜} (d0 : ¬d = 0) (e0 : ¬e = 0) (t0 : ¬t = 0) (h : ¬d + e * t = 0) :
    HasLogarithmicDerivativeAt (fun v => 2 + -1 * 2 * (1 + e * v * d⁻¹)⁻¹) (d * (t * (d + e * t))⁻¹) t := by
  have h1 : HasLogarithmicDerivativeAt (fun v : 𝕜 => v) t⁻¹ t := ⟨t0, (hasDerivAt_id' t).congr_deriv (by field_simp)⟩
  have h2 := ((HasLogarithmicDerivativeAt.const (mul_ne_zero (mul_ne_zero two_ne_zero e0) (inv_ne_zero d0)) t).mul h1).mul
    (hasLogarithmicDerivativeAt_one_add_mul_div d0 h).inv
  refine (h2.congr ?_).congr_logarithmic_derivative ?_
  · have hc : ContinuousAt (fun v => 1 + e * v * d⁻¹) t := (hasLogarithmicDerivativeAt_one_add_mul_div d0 h).2.continuousAt
    filter_upwards [hc.eventually_ne (hasLogarithmicDerivativeAt_one_add_mul_div d0 h).1] with v hv
    have hv' : ¬d + e * v = 0 := fun h => hv (by field_simp; rw [mul_zero]; exact h)
    field_simp
    ring
  · clear h1 h2
    generalize hD : d + e * t = D at h ⊢
    rw [show d = D - e * t by rw [← hD]; ring]
    field_simp
    ring

theorem hasLogarithmicDerivativeAt_two_div_one_add_mul [CharZero 𝕜] {c t : 𝕜} (h : ¬1 + c * t = 0) :
    HasLogarithmicDerivativeAt (fun v => 2 * (1 + c * v)⁻¹) (-(c * (1 + c * t)⁻¹)) t :=
  ((HasLogarithmicDerivativeAt.const two_ne_zero t).mul (hasLogarithmicDerivativeAt_linear h).inv).congr_logarithmic_derivative (zero_add _)

theorem hasLogarithmicDerivativeAt_moebius [CharZero 𝕜] {c d e t : 𝕜} (c0 : ¬c = 0) (k0 : ¬c * d + e = 0) (h : ¬1 + c * t = 0) (h' : ¬d + e * t = 0) :
    HasLogarithmicDerivativeAt (fun v => 2 * c * (d + e * v) * ((c * d + e) * (1 + c * v))⁻¹) (e * (d + e * t)⁻¹ + -(c * (1 + c * t)⁻¹)) t :=
  (((HasLogarithmicDerivativeAt.const (mul_ne_zero two_ne_zero c0) t).mul (hasLogarithmicDerivativeAt_linear h')).mul
    ((HasLogarithmicDerivativeAt.const k0 t).mul (hasLogarithmicDerivativeAt_linear h)).inv).congr_logarithmic_derivative (by ring)

theorem moebius_logDeriv_ne_zero {c d e t : 𝕜} (k0 : ¬c * d + -e = 0) (h : ¬1 + c * t = 0) (h' : ¬d + e * t = 0) :
    ¬e * (d + e * t)⁻¹ + -(c * (1 + c * t)⁻¹) = 0 := fun h0 => k0 (by
  have h1 : (e * (d + e * t)⁻¹ + -(c * (1 + c * t)⁻¹)) * ((d + e * t) * (1 + c * t)) = e * (1 + c * t) - c * (d + e * t) := by
    rw [add_mul, mul_assoc, inv_mul_cancel_left₀ h', neg_mul, mul_assoc c, mul_comm (d + e * t), inv_mul_cancel_left₀ h, sub_eq_add_neg]
  rw [h0, zero_mul] at h1
  linear_combination h1)

end OSR.Toolkit
