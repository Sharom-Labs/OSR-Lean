module

public import OSR.Heads.EllipticE
import OSR.Toolkit.EllipticArc
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! Real elliptic E on the two written radical charts of a conjugate cosecant pair. -/

namespace OSR.Toolkit
open OSR.Heads Filter Topology

variable (a b c d e f : ℝ)

def conjugateCscU (v : ℝ) : ℝ := a + b * RealFunctions.csc (e + f * v)
def conjugateCscV (v : ℝ) : ℝ := c + d * RealFunctions.csc (e + f * v)
def conjugateCscX (v : ℝ) : ℝ := c * (conjugateCscV c d e f v)⁻¹
def conjugateCscY (v : ℝ) : ℝ := c * d * conjugateCscU a b e f v * ((b * c + a * d) * conjugateCscV c d e f v)⁻¹
def conjugateCscArc (v : ℝ) : ℝ := c * Real.cot (e + f * v) * (conjugateCscV c d e f v)⁻¹
def conjugateCscParameter : ℝ := (a * d - b * c) * (b * c + a * d)⁻¹

variable {a b c d e f t : ℝ}

/-- Both written roots divide out locally. Their positivity supplies the arcsine and elliptic path domains. -/
theorem hasDerivAt_conjugate_cosecant_elliptic (hcd : c ^ 2 = d ^ 2) (hf : f ≠ 0) (hq : 0 < d * (b * c + a * d))
    (h : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 ∧ conjugateCscV c d e f v ≠ 0 ∧
      0 < conjugateCscX c d e f v ∧ 0 < conjugateCscY a b c d e f v) :
    let U := conjugateCscU a b e f
    let V := conjugateCscV c d e f
    let X := conjugateCscX c d e f
    let Y := conjugateCscY a b c d e f
    let w := conjugateCscArc c d e f
    let m := conjugateCscParameter a b c d
    (∀ᶠ v in 𝓝 t, -1 ≤ w v ∧ w v ≤ 1 ∧ RealEllipticEDomain (Real.arcsin (w v)) m ∧ 0 < U v) ∧
      HasDerivAt (fun v => -√(U v) * √(X v) * (d * f * √(Y v))⁻¹ * realEllipticE (Real.arcsin (w v)) m)
        (RealFunctions.csc (e + f * t) * √(U t) * (V t)⁻¹) t := by
  dsimp only
  let U := conjugateCscU a b e f
  let V := conjugateCscV c d e f
  let X := conjugateCscX c d e f
  let Y := conjugateCscY a b c d e f
  let w := conjugateCscArc c d e f
  let m := conjugateCscParameter a b c d
  let N := b * c + a * d
  let S := fun v => RealFunctions.csc (e + f * v)
  let C := fun v => Real.cot (e + f * v)
  have hd := (mul_ne_zero_iff.1 hq.ne').1
  have hN : N ≠ 0 := (mul_ne_zero_iff.1 hq.ne').2
  have hk : 0 < d * N⁻¹ := by simpa [N, div_eq_mul_inv] using div_pos_iff.2 (mul_pos_iff.1 hq)
  have hsq (v : ℝ) (hv : Real.sin (e + f * v) ≠ 0) : -C v ^ 2 = 1 - S v ^ 2 := by
    simp only [S, C, RealFunctions.csc, Real.cot_eq_cos_div_sin]
    field_simp [hv]
    linear_combination -(Real.sin_sq_add_cos_sq (e + f * v))
  have fac (v : ℝ) (hv : Real.sin (e + f * v) ≠ 0) (hV : V v ≠ 0) :
      1 - w v ^ 2 = 2 * X v ∧ 1 - m * w v ^ 2 = 2 * Y v := by
    have he := hsq v hv
    constructor
    · change 1 - (c * C v * (V v)⁻¹)^2 = 2 * (c * (V v)⁻¹)
      field_simp [hV]
      dsimp only [V, conjugateCscV]
      change _ + _ = _
      linear_combination c^2 * he - (S v)^2 * (sub_eq_zero.mpr hcd)
    · change 1 - ((a*d-b*c)*N⁻¹) * (c * C v * (V v)⁻¹)^2 = 2 * (c*d*U v*(N*V v)⁻¹)
      field_simp [hV,hN]
      dsimp only [N]
      change (b*c+a*d)*(c+d*S v)^2 - c^2*(a*d-b*c)*C v^2 = d*c*(c+d*S v)*2*(a+b*S v)
      linear_combination -(b*c-a*d)*c^2*he + (b*c-a*d)*(S v)^2*(sub_eq_zero.mpr hcd)
  obtain ⟨hs0,hV0,_,_⟩ := h.self_of_nhds
  have ⟨hS,hC⟩ := hasDerivAt_real_csc_linear_and_cot_linear e f t hs0
  change HasDerivAt S (-(S t * C t) * f) t at hS
  change HasDerivAt C (-(S t ^ 2) * f) t at hC
  have dw : HasDerivAt w (-(d*f*S t*(V t)⁻¹)) t := by
    refine ((hC.const_mul c).fun_mul (((hS.const_mul d).const_add c).fun_inv hV0)).congr_deriv ?_
    change c*(-(S t^2)*f)*(V t)⁻¹ + c*C t*(-(d*(-(S t*C t)*f))/(V t)^2) = _
    have hh := hsq t hs0
    change V t ≠ 0 at hV0
    field_simp [hV0]
    dsimp only [V,conjugateCscV]
    linear_combination -c*d*S t*hh - S t^2*(sub_eq_zero.mpr hcd)
  have hY (v : ℝ) : Y v = (d * N⁻¹) * (U v * X v) := by
    simp only [Y,X,U,V,N,conjugateCscY,conjugateCscX,mul_inv]; ring
  have hu : ∀ᶠ v in 𝓝 t, 0 < U v := h.mono fun v ⟨_,_,hx,hy⟩ => by
    change 0 < Y v at hy
    rw [hY v] at hy
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hy hk.le) hx.le
  let E : OSR.HeadInterpretation ℝ := .none
  let R := EllipticRadicandLaws.real E
  have rs₁ := h.mono fun v ⟨hs,hv,hx,_⟩ => R.pos (1-w v^2) (show 0 < 1-w v^2 by
    rw [(fac v hs hv).1]; exact mul_pos zero_lt_two hx)
  have rs₂ := h.mono fun v ⟨hs,hv,_,hy⟩ => R.pos (1-m*w v^2) (show 0 < 1-m*w v^2 by
    rw [(fac v hs hv).2]; exact mul_pos zero_lt_two hy)
  obtain ⟨hAmp,hDom,hD⟩ := (EllipticIntegralDerivativeLaws.real E).hasDerivAt_ellipticE_of_arcsin rs₁ rs₂ dw
  have hK : ∀ᶠ v in 𝓝 t, -√(U v) * √(X v) * (d*f*√(Y v))⁻¹ = -(d*f*√(d*N⁻¹))⁻¹ := by
    filter_upwards [hu,h] with v huv ⟨_,_,hx,_⟩
    rw [hY, Real.sqrt_mul hk.le, Real.sqrt_mul huv.le]
    have hx0 : √(X v) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hx)
    generalize √(X v) = z at hx0 ⊢
    generalize √(d * N⁻¹) = k
    field_simp [(Real.sqrt_pos.2 huv).ne', hx0, hd, hf, hN]
  have hap : ∀ᶠ v in 𝓝 t, -1 ≤ w v ∧ w v ≤ 1 := hAmp
  refine ⟨(hap.and (hDom.and hu)).mono (fun _ ⟨ha,hd,hu⟩ => ⟨ha.1,ha.2,hd,hu⟩), ((hD.const_mul (-(d*f*√(d*N⁻¹))⁻¹)).congr_of_eventuallyEq (hK.mono fun v hv => ?_)).congr_deriv ?_⟩
  · change -√(U v) * √(X v) * (d*f*√(Y v))⁻¹ * realEllipticE _ _ = _
    rw [hv]
    rfl
  · change -(d*f*√(d*N⁻¹))⁻¹ * (√(1-m*w t^2) * ((√(1-w t^2))⁻¹ * _)) = S t*√(U t)*(V t)⁻¹
    rw [(fac t hs0 hV0).1,(fac t hs0 hV0).2,Real.sqrt_mul zero_le_two,Real.sqrt_mul zero_le_two,
      hY,Real.sqrt_mul hk.le,Real.sqrt_mul hu.self_of_nhds.le]
    have hx0 : √(X t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h.self_of_nhds.2.2.1)
    have hk0 : √(d * N⁻¹) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hk)
    change V t ≠ 0 at hV0
    generalize √(X t) = z at hx0 ⊢
    generalize √(d * N⁻¹) = k at hk0 ⊢
    field_simp [hx0,hk0,hN,hd,hf,hV0, Real.sqrt_ne_zero'.2 zero_lt_two]

/-- An interval of the conjugate chart is reached at the extremum with sine `d/c`. -/
theorem conjugate_cosecant_chart_near_extremum (hcd : c^2 = d^2) (hf : f ≠ 0) (hq : 0 < d*(b*c+a*d)) :
    ∃ t, ∀ᶠ v in 𝓝 t, Real.sin (e+f*v) ≠ 0 ∧ conjugateCscV c d e f v ≠ 0 ∧
      0 < conjugateCscX c d e f v ∧ 0 < conjugateCscY a b c d e f v ∧ 0 < conjugateCscU a b e f v := by
  have hd := (mul_ne_zero_iff.1 hq.ne').1
  have hN := (mul_ne_zero_iff.1 hq.ne').2
  have hc : c ≠ 0 := by
    intro he
    exact pow_ne_zero 2 hd (by simpa [he] using hcd.symm)
  obtain hdc | hdc := sq_eq_sq_iff_eq_or_eq_neg.1 hcd
  all_goals
    let θ := (d/c)*(Real.pi/2)
    let t := (θ-e)/f
    have hθ : e+f*t = θ := by dsimp [t]; field_simp; ring
    have hs : Real.sin (e+f*t) = d/c := by
      rw [hθ]; dsimp [θ]
      first | rw [← hdc]; simp [hc] | rw [show d = -c by linarith]; simp [hc, Real.sin_neg]
    have hs0 := hs ▸ div_ne_zero hd hc
    have hv : conjugateCscV c d e f t = 2*c := by
      simp only [conjugateCscV, RealFunctions.csc, hs]; field_simp; ring
    have hu : conjugateCscU a b e f t = (b*c+a*d)/d := by
      simp only [conjugateCscU, RealFunctions.csc, hs]; field_simp; ring
    have hx : conjugateCscX c d e f t = 1/2 := by
      simp only [conjugateCscX,hv]; field_simp
    have hy : conjugateCscY a b c d e f t = 1/2 := by
      simp only [conjugateCscY,hv,hu]
      generalize b*c+a*d = n at hN ⊢
      field_simp
    have hV0 : conjugateCscV c d e f t ≠ 0 := hv ▸ mul_ne_zero two_ne_zero hc
    have hU0 : 0 < conjugateCscU a b e f t := by
      rw [hu]; exact div_pos_iff.2 (mul_pos_iff.1 (by simpa only [mul_comm] using hq))
    have hsin : ContinuousAt (fun v : ℝ => Real.sin (e+f*v)) t := by fun_prop
    have hcsc : ContinuousAt (fun v => RealFunctions.csc (e+f*v)) t := by
      simpa [RealFunctions.csc,one_div] using hsin.fun_inv₀ hs0
    have hVc : ContinuousAt (conjugateCscV c d e f) t := (hcsc.const_mul d).const_add c
    have hUc : ContinuousAt (conjugateCscU a b e f) t := (hcsc.const_mul b).const_add a
    have hXc : ContinuousAt (conjugateCscX c d e f) t := (hVc.fun_inv₀ hV0).const_mul c
    have hYc : ContinuousAt (conjugateCscY a b c d e f) t :=
      (hUc.const_mul (c*d)).fun_mul ((hVc.const_mul (b*c+a*d)).fun_inv₀ (mul_ne_zero hN hV0))
    exact ⟨t, (hsin.eventually_ne hs0).and ((hVc.eventually_ne hV0).and
      ((hXc.eventually (lt_mem_nhds (hx ▸ half_pos one_pos))).and
       ((hYc.eventually (lt_mem_nhds (hy ▸ half_pos one_pos))).and (hUc.eventually (lt_mem_nhds hU0)))))⟩

end OSR.Toolkit
