module

public import OSR.Interp
import OSR.Toolkit.Secant

@[expose] public section

/-! Real differentiation of cosecant and the product identity for its paired affine radicands. -/

namespace OSR.Toolkit

open Filter Topology

/-- A differentiable factor times a continuous one has derivative zero if both vanish. -/
theorem hasDerivAt_mul_continuous_of_eq_zero {C B : ℝ → ℝ} {t C' : ℝ}
    (hC : HasDerivAt C C' t) (hB : ContinuousAt B t) (hC0 : C t = 0) (hB0 : B t = 0) :
    HasDerivAt (fun v => C v * B v) 0 t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h := hC.tendsto_slope.mul (hB.mono_left nhdsWithin_le_nhds)
  rw [hB0, mul_zero] at h
  apply h.congr
  intro v
  simp only [slope, hC0, zero_mul, sub_zero, vsub_eq_sub, smul_eq_mul]
  ring

/-- Differentiate cosecant and cotangent and express the product of the paired radicands. -/
theorem cosecant_root_data {a b c d e f t : ℝ}
    (hx : b * c + a * d = 0) (hq : a ^ 2 + -b ^ 2 = 0) (ha0 : a ≠ 0)
    (hsin : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0) :
    let θ := fun v => e + f * v
    let S := fun v => RealFunctions.csc (θ v)
    let C := fun v => Real.cot (θ v)
    HasDerivAt S (-(S t * C t * f)) t ∧
      HasDerivAt C (-f / Real.sin (θ t) ^ 2) t ∧
      ∀ᶠ v in 𝓝 t, (a + b * S v) * (c + d * S v) = -(a * c) * C v ^ 2 := by
  let θ := fun v => e + f * v
  let S := fun v => RealFunctions.csc (θ v)
  let C := fun v => Real.cot (θ v)
  let U := fun v => a + b * S v
  let V := fun v => c + d * S v
  have hl : HasDerivAt θ f t := by simpa [θ] using ((hasDerivAt_id' t).const_mul f).const_add e
  have hs : HasDerivAt S (-(S t*C t*f)) t := by
    refine ((hl.sin.fun_inv hsin.self_of_nhds).congr_of_eventuallyEq (.of_forall ?_)).congr_deriv ?_
    · simp [S,RealFunctions.csc,one_div]
    · simp [S,C,RealFunctions.csc,Real.cot_eq_cos_div_sin,div_eq_mul_inv]
      ring
  have hk := hasDerivAt_real_cot_comp hl hsin.self_of_nhds
  have hbd : b*d = -(a*c) := by
    apply mul_left_cancel₀ ha0
    linear_combination b * hx + c * hq
  have hp : ∀ᶠ v in 𝓝 t, U v * V v = -(a*c) * C v^2 := by
    filter_upwards [hsin] with v hv
    change Real.sin (θ v) ≠ 0 at hv
    have htrig : S v^2 = 1+C v^2 := by
      simp only [S,C,RealFunctions.csc,Real.cot_eq_cos_div_sin]
      field_simp [hv]
      linear_combination -(Real.sin_sq_add_cos_sq (θ v))
    simp only [U,V]
    linear_combination S v * hx + S v^2*hbd - a*c*htrig
  exact ⟨hs, hk, hp⟩

end OSR.Toolkit
