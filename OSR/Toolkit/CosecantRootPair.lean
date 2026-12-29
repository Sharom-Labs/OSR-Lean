module

public import OSR.Interp
import Mathlib.Analysis.SpecialFunctions.Sqrt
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

/-- The quotient of the paired radial factors by the cotangent has constant square and locally constant sign. -/
theorem constant_cosecant_log_factor {S C : ℝ → ℝ} {a b c d f t C' : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0)
    (hs : HasDerivAt S (-(S t*C t*f)) t) (hC : HasDerivAt C C' t)
    (hUV : ∀ᶠ v in 𝓝 t, 0 < a+b*S v ∧ 0 ≤ c+d*S v ∧
      (a+b*S v)*(c+d*S v) = -(a*c)*C v^2) (hVp : 0 < c+d*S t) :
    HasDerivAt (fun v => a*c*C v/(b*f*Real.sqrt (a+b*S v)*Real.sqrt (c+d*S v))) 0 t := by
  let U := fun v => a+b*S v
  let V := fun v => c+d*S v
  let A := fun v => Real.sqrt (U v)
  let B := fun v => Real.sqrt (V v)
  let K := fun v => a*c*C v/(b*f*A v*B v)
  obtain ⟨hU, _, hUVt⟩ := hUV.self_of_nhds
  have hu := (hs.const_mul b).const_add a
  have hv := (hs.const_mul d).const_add c
  have hA : DifferentiableAt ℝ A t := hu.differentiableAt.sqrt hU.ne'
  have hB : DifferentiableAt ℝ B t := hv.differentiableAt.sqrt hVp.ne'
  have ha0 : A t ≠ 0 := (Real.sqrt_pos_of_pos hU).ne'
  have hb0 : B t ≠ 0 := (Real.sqrt_pos_of_pos hVp).ne'
  have cot0 : C t ≠ 0 := fun h => (mul_ne_zero hU.ne' hVp.ne') (by simpa [h] using hUVt)
  have den0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hf) ha0) hb0
  have hk0 : K t ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero ha hc) cot0) den0
  have hk : DifferentiableAt ℝ K t := (hC.differentiableAt.const_mul (a*c)).fun_div
    ((hA.const_mul (b*f)).fun_mul hB) den0
  have hnear : ∀ᶠ v in 𝓝 t, 0 < V v := hv.continuousAt.eventually (Ioi_mem_nhds hVp)
  have hk2 : ∀ᶠ v in 𝓝 t, K v ^ 2 = -(a*c)/(b*f)^2 := by
    filter_upwards [hUV,hnear] with v ⟨h1,h2,h3⟩ h4
    have eA : A v ^ 2 = U v := Real.sq_sqrt h1.le
    have eB : B v ^ 2 = V v := Real.sq_sqrt h2
    simp only [K,div_pow,mul_pow,eA,eB]
    field_simp [hb,hf,show U v ≠ 0 from h1.ne',show V v ≠ 0 from h4.ne']
    linear_combination h3
  have e := (hk.hasDerivAt.fun_pow 2).unique ((hasDerivAt_const t (-(a*c)/(b*f)^2)).congr_of_eventuallyEq hk2)
  have hdk : deriv K t = 0 := by simpa [hk0] using e
  exact hdk ▸ hk.hasDerivAt

end OSR.Toolkit
