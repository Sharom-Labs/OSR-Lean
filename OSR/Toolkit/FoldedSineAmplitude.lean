module

public import OSR.Toolkit.EllipticWrittenDomain
import OSR.Toolkit.EllipticReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section
namespace OSR.Toolkit
open OSR.Heads Filter Topology

/-- Wrap the phase into `(-π/2, π/2)` without changing the squared sine or local derivative. -/
theorem foldedSineAmplitude {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.arctan (Real.tan x)) 1 θ ∧
      Real.sin (Real.arctan (Real.tan θ)) ^ 2 = Real.sin θ ^ 2 := by
  have hsum : 1 + Real.tan θ ^ 2 = (Real.cos θ ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ]
  constructor
  · refine ((Real.hasDerivAt_arctan (Real.tan θ)).comp θ (Real.hasDerivAt_tan hc)).congr_deriv ?_
    rw [hsum]
    field_simp
  · rw [Real.sin_arctan, div_pow, Real.sq_sqrt (by positivity), hsum, Real.tan_eq_sin_div_cos, div_pow]
    field_simp

/-- When `m > 1`, a locally nonnegative sine radicand is strictly positive and its phase can be folded. -/
theorem foldedSineRadicand {m e f t : ℝ} (hm : 1 < m) (hf : f ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, 0 ≤ 1 - m * Real.sin (e + f * v) ^ 2) :
    Real.cos (e + f * t) ≠ 0 ∧ RealEllipticDomain (Real.arctan (Real.tan (e + f * t))) m := by
  have hc : Real.cos (e + f * t) ≠ 0 := by
    intro hc
    have h1 := h.self_of_nhds
    have hs := Real.sin_sq_add_cos_sq (e + f * t)
    rw [hc, zero_pow two_ne_zero, add_zero] at hs
    rw [hs, mul_one] at h1
    linarith
  refine ⟨hc, realEllipticDomain_of_abs_le (Real.neg_pi_div_two_lt_arctan _).le (Real.arctan_lt_pi_div_two _).le ?_⟩
  rw [(foldedSineAmplitude hc).2]
  by_contra! h0
  have hEq := le_antisymm h0 h.self_of_nhds
  have hs : Real.sin (e + f * t) ≠ 0 := by
    intro hs
    rw [hs, zero_pow two_ne_zero, mul_zero, sub_zero] at hEq
    norm_num at hEq
  have hd := ((((((hasDerivAt_id' t).const_mul f).const_add e).sin).pow 2).const_mul m).const_sub 1
  have hw := mul_ne_zero (ne_of_gt (by linarith : 0 < m))
    (mul_ne_zero (mul_ne_zero two_ne_zero hs) (mul_ne_zero hc hf))
  have hd' : HasDerivAt (fun v => 1 - m * Real.sin (e + f * v) ^ 2)
      (-(m * (2 * Real.sin (e + f * t) * (Real.cos (e + f * t) * f)))) t := by
    simpa [id] using hd
  have hp := pos_of_eventually_nonneg_of_hasDerivAt_ne_zero hd' (neg_ne_zero.mpr hw) h
  exact h0.not_gt hp

end OSR.Toolkit
