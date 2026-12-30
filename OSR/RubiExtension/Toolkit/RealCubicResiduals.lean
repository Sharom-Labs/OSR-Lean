module

public import OSR.RubiExtension.Toolkit.RealChartTerminal
public import OSR.RubiExtension.Toolkit.RealCubicCharts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The real cubic kernels on bounded and unbounded intervals -/
namespace OSR.RubiExtension.Toolkit

open OSR.Heads

private theorem real_legendre_root_sq {k x : ℝ} (hx : 0 < x) (hx₁ : x < 1) (hk : 0 < 1-k*x) :
    realLegendreRoot k x ^ 2 = x*(1-x)*(1-k*x) := by
  unfold realLegendreRoot
  rw [mul_pow,mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt (sub_pos.mpr hx₁).le,Real.sq_sqrt hk.le]

private theorem real_legendre_root_deriv {k x : ℝ} (hx : 0 < x) (hx₁ : x < 1) (hk : 0 < 1-k*x) :
    HasDerivAt (realLegendreRoot k) ((1-2*(1+k)*x+3*k*x^2)/(2*realLegendreRoot k x)) x := by
  have h₀ := (Real.hasDerivAt_sqrt hx.ne')
  have h₁ := (Real.hasDerivAt_sqrt (sub_pos.mpr hx₁).ne').comp x ((hasDerivAt_id x).const_sub 1)
  have h₂ := (Real.hasDerivAt_sqrt hk.ne').comp x (((hasDerivAt_id x).const_mul k).const_sub 1)
  refine ((h₀.fun_mul h₁).fun_mul h₂).congr_deriv ?_
  simp only [Function.comp_apply, id_eq, mul_one, zero_sub, realLegendreRoot]
  field_simp [(Real.sqrt_pos.mpr hx).ne', (Real.sqrt_pos.mpr (sub_pos.mpr hx₁)).ne', (Real.sqrt_pos.mpr hk).ne']
  rw [mul_comm x k, Real.sq_sqrt hx.le,Real.sq_sqrt (sub_pos.mpr hx₁).le,Real.sq_sqrt hk.le]
  ring

/-- The pole at the branch endpoint `u = 1` is algebraic plus second kind,
not a third-kind pole. It occurs when an affine remainder in the old
cubic variable is expressed in the reciprocal chart. -/
theorem real_legendre_branch_one {k x : ℝ} (hx : 0 < x) (hx₁ : x < 1) (hk : 0 < 1-k*x)
    (hk₁ : k ≠ 1) :
    HasDerivAt (fun t => 2/(1-k) * (realLegendreRoot k t/(1-t) - realEllipticE (realAmplitude t) k + (1-k)*realEllipticF (realAmplitude t) k))
      (((1-x)*realLegendreRoot k x)⁻¹) x := by
  have hY := real_legendre_root_deriv hx hx₁ hk
  have hS := real_legendre_root_sq hx hx₁ hk
  have hn := (sub_pos.mpr hx₁).ne'
  have hYn : realLegendreRoot k x ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at hS
    exact (mul_pos (mul_pos hx (sub_pos.mpr hx₁)) hk).ne' hS.symm
  have hA := hY.fun_div ((hasDerivAt_id x).const_sub 1) hn
  have hf : HasDerivAt (fun t => realLegendreRoot k t/(1-t))
      ((k*(1-x)+(1-k)/(1-x))/(2*realLegendreRoot k x)) x := by
    refine hA.congr_deriv ?_
    simp only [id_eq,zero_sub,mul_neg_one,sub_neg_eq_add]
    field_simp [hn,hYn]
    rw [Real.sq_sqrt hx.le,Real.sq_sqrt (sub_pos.mpr hx₁).le,Real.sq_sqrt hk.le]
    ring
  have hE := real_legendre_elliptic_e hx hx₁ hk
  have hF := (real_legendre_first hx hx₁ hk).div_const 2
  have hF' : HasDerivAt (fun t => realEllipticF (realAmplitude t) k)
      ((realLegendreRoot k x)⁻¹/2) x := by
    convert hF using 1
    funext t
    ring
  refine (((hf.fun_sub hE).fun_add (hF'.const_mul (1-k))).const_mul (2/(1-k))).congr_deriv ?_
  field_simp [hn,hYn,sub_ne_zero.mpr hk₁.symm]
  ring

/-- The reciprocal chart converts an affine remainder into an affine
combination of `1` and the branch pole at `u=1`. -/
theorem real_cubic_unbounded_affine_weight {b c x A B : ℝ} (hxb : x ≠ b) (hbc : b ≠ c) :
    let u := (x-c)/(x-b)
    A+B*x = A+B*b+B*(c-b)/(1-u) := by
  dsimp
  have he : 1-(x-c)/(x-b) = (c-b)/(x-b) := by field_simp [sub_ne_zero.mpr hxb]; ring
  rw [he]
  field_simp [sub_ne_zero.mpr hxb,sub_ne_zero.mpr hbc.symm]
  ring

/-- A pole mapped to infinity is affine in the reciprocal coordinate. -/
theorem real_cubic_unbounded_pole_at_b {b c x : ℝ} (hxb : x ≠ b) (hbc : b ≠ c) :
    (x-b)⁻¹ = (1-(x-c)/(x-b))/(c-b) := by
  field_simp [sub_ne_zero.mpr hxb,sub_ne_zero.mpr hbc.symm]
  ring

/-- Every other pole is a constant plus a simple pole in the reciprocal
coordinate. The exceptional destination `u=0` can only arise from `c`. -/
theorem real_cubic_unbounded_finite_pole {b c x ρ : ℝ} (hxb : x ≠ b) (hxρ : x ≠ ρ)
    (hbρ : b ≠ ρ) (hbc : b ≠ c) :
    let u := (x-c)/(x-b)
    let z := (ρ-c)/(ρ-b)
    u ≠ z ∧ (x-ρ)⁻¹ = (-1+(1-z)/(u-z))/(ρ-b) := by
  dsimp only
  have he : (x-c)/(x-b)-(ρ-c)/(ρ-b) = (c-b)*(x-ρ)/((x-b)*(ρ-b)) := by
    field_simp [sub_ne_zero.mpr hxb,sub_ne_zero.mpr hbρ.symm]
    ring
  have hn := div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hbc.symm) (sub_ne_zero.mpr hxρ))
    (mul_ne_zero (sub_ne_zero.mpr hxb) (sub_ne_zero.mpr hbρ.symm))
  refine ⟨fun h => hn (by rw [← he,h,sub_self]),?_⟩
  rw [he]
  field_simp [sub_ne_zero.mpr hxb,sub_ne_zero.mpr hbρ.symm,sub_ne_zero.mpr hxρ,sub_ne_zero.mpr hbc.symm]
  ring

private theorem legendre_pos_of_lt_one {k u : ℝ} (hu : 0 < u) (hu₁ : u < 1) (hk : k < 1) : 0 < 1-k*u := by
  have h := mul_lt_mul_of_pos_right hk hu
  linarith

/-- Affine remainder on the bounded positive interval: the usual
first/second-kind combination in the affine amplitude. -/
theorem real_cubic_bounded_affine {a b c x q Y A B : ℝ} (hab : a < b) (hbc : b < c)
    (hx : a < x ∧ x < b) (hq : 0 < q) (hs : Y^2 = q*((x-a)*(x-b)*(x-c))) :
    let U (t : ℝ) := (t-a)/(b-a)
    let k := (b-a)/(c-a)
    let C₀ := realLegendreRoot k (U x)/((b-a)⁻¹*Y)
    HasDerivAt (fun t => C₀*(2*(A+B*a)*realEllipticF (realAmplitude (U t)) k +
      (2*B*(b-a)/k)*(realEllipticF (realAmplitude (U t)) k-realEllipticE (realAmplitude (U t)) k)))
      ((A+B*x)/Y) x := by
  obtain ⟨hu,hu₁,hk,he⟩ := real_cubic_chart_bounded hab hbc hx
  let u := (x-a)/(b-a)
  let k := (b-a)/(c-a)
  have hk' := legendre_pos_of_lt_one hu hu₁ hk
  have hk₀ : k ≠ 0 := div_ne_zero (sub_pos.mpr hab).ne' (sub_pos.mpr (hab.trans hbc)).ne'
  have h := ((hasDerivAt_id x).sub_const a).div_const (b-a)
  have hU : HasDerivAt (fun t => (t-a)/(b-a)) (b-a)⁻¹ x := by simpa using h
  have hEq : (b-a)⁻¹ ^ 2 * Y^2 = (q*(c-a))*u*(1-u)*(1-k*u) := by
    rw [hs]
    linear_combination q*he
  have hd := ((real_legendre_first hu hu₁ hk').const_mul (A+B*a)).fun_add
    ((real_legendre_second hu hu₁ hk' hk₀).const_mul (B*(b-a)))
  have hD := (real_chart_terminal (U := fun t => (t-a)/(b-a)) (x := x)
    (H := A+B*a+(B*(b-a))*u) hu hu₁ hk' (mul_pos hq (sub_pos.mpr (hab.trans hbc))) hEq hU
    (hd.congr_deriv (by simp only [div_eq_mul_inv]; ring))).2
  have hW : A+B*x = A+B*a+(B*(b-a))*u := by
    dsimp [u]
    field_simp [(sub_pos.mpr hab).ne']
    ring
  dsimp only
  rw [hW]
  refine HasDerivAt.congr_of_eventuallyEq hD (Filter.Eventually.of_forall ?_)
  intro t
  dsimp only
  ring

/-- Affine remainder on the unbounded positive interval: the reciprocal
chart sends its linear term to the branch pole `u=1`, whose primitive is
algebraic plus first and second kind, with no spurious Pi head. -/
theorem real_cubic_unbounded_affine {a b c x q Y A B : ℝ} (hab : a < b) (hbc : b < c)
    (hx : c < x) (hq : 0 < q) (hs : Y^2 = q*((x-a)*(x-b)*(x-c))) :
    let U (t : ℝ) := (t-c)/(t-b)
    let k := (b-a)/(c-a)
    let C₀ := realLegendreRoot k (U x)/(((c-b)/(x-b)^2)*Y)
    HasDerivAt (fun t => C₀*(2*(A+B*b)*realEllipticF (realAmplitude (U t)) k +
      (2*B*(c-b)/(1-k))*(realLegendreRoot k (U t)/(1-U t) - realEllipticE (realAmplitude (U t)) k +
        (1-k)*realEllipticF (realAmplitude (U t)) k))) ((A+B*x)/Y) x := by
  obtain ⟨hu,hu₁,hk,hU,he⟩ := real_cubic_chart_unbounded hab hbc hx
  let u := (x-c)/(x-b)
  let k := (b-a)/(c-a)
  have hk' := legendre_pos_of_lt_one hu hu₁ hk
  have hEq : ((c-b)/(x-b)^2)^2*Y^2 = (q*(c-a))*u*(1-u)*(1-k*u) := by
    rw [hs]
    linear_combination q*he
  have hd := ((real_legendre_first hu hu₁ hk').const_mul (A+B*b)).fun_add
    ((real_legendre_branch_one hu hu₁ hk' hk.ne).const_mul (B*(c-b)))
  have hD := (real_chart_terminal (U := fun t => (t-c)/(t-b)) (x := x)
    (H := A+B*b+B*(c-b)/(1-u)) hu hu₁ hk' (mul_pos hq (sub_pos.mpr (hab.trans hbc))) hEq hU
    (hd.congr_deriv (by simp only [div_eq_mul_inv,mul_inv]; ring))).2
  dsimp only
  rw [real_cubic_unbounded_affine_weight (A := A) (B := B) (ne_of_gt (hbc.trans hx)) hbc.ne]
  refine HasDerivAt.congr_of_eventuallyEq hD (Filter.Eventually.of_forall ?_)
  intro t
  dsimp only
  ring

/-- A nonbranch pole on the unbounded interval needs a first-kind correction
as well as the third-kind term, because the coordinate is fractional linear. -/
theorem real_cubic_unbounded_pole {a b c x q Y ρ : ℝ} (hab : a < b) (hbc : b < c)
    (hx : c < x) (hq : 0 < q) (hs : Y^2 = q*((x-a)*(x-b)*(x-c)))
    (hxρ : x ≠ ρ) (hbρ : b ≠ ρ) (hcρ : c ≠ ρ) :
    let U (t : ℝ) := (t-c)/(t-b)
    let k := (b-a)/(c-a)
    let z := U ρ
    let C₀ := realLegendreRoot k (U x)/(((c-b)/(x-b)^2)*Y)
    HasDerivAt (fun t => C₀*((-2*realEllipticF (realAmplitude (U t)) k -
      (2*(1-z)/z)*realEllipticPi z⁻¹ (realAmplitude (U t)) k)/(ρ-b)))
      ((x-ρ)⁻¹/Y) x := by
  obtain ⟨hu,hu₁,hk,hU,he⟩ := real_cubic_chart_unbounded hab hbc hx
  let u := (x-c)/(x-b)
  let z := (ρ-c)/(ρ-b)
  let k := (b-a)/(c-a)
  have hk' := legendre_pos_of_lt_one hu hu₁ hk
  obtain ⟨huz,hW⟩ := real_cubic_unbounded_finite_pole (ne_of_gt (hbc.trans hx)) hxρ hbρ hbc.ne
  have hz : z ≠ 0 := div_ne_zero (sub_ne_zero.mpr hcρ.symm) (sub_ne_zero.mpr hbρ.symm)
  have hEq : ((c-b)/(x-b)^2)^2*Y^2 = (q*(c-a))*u*(1-u)*(1-k*u) := by
    rw [hs]
    linear_combination q*he
  have hd := (((real_legendre_first hu hu₁ hk').neg).fun_add
    ((real_legendre_third hu hu₁ hk' hz huz).const_mul (1-z))).div_const (ρ-b)
  have hD := (real_chart_terminal (U := fun t => (t-c)/(t-b)) (x := x)
    (H := (-1+(1-z)/(u-z))/(ρ-b)) hu hu₁ hk' (mul_pos hq (sub_pos.mpr (hab.trans hbc))) hEq hU
    (hd.congr_deriv (by simp only [div_eq_mul_inv,mul_inv]; ring))).2
  dsimp only
  rw [hW]
  refine HasDerivAt.congr_of_eventuallyEq hD (Filter.Eventually.of_forall ?_)
  intro t
  simp only [Pi.neg_apply]
  ring

/-- In the bounded affine chart a simple nonbranch pole transports directly
to the third kind, without a first-kind correction. -/
theorem real_cubic_bounded_pole {a b c x q Y ρ : ℝ} (hab : a < b) (hbc : b < c)
    (hx : a < x ∧ x < b) (hq : 0 < q) (hs : Y^2 = q*((x-a)*(x-b)*(x-c)))
    (hxρ : x ≠ ρ) (haρ : a ≠ ρ) :
    let U (t : ℝ) := (t-a)/(b-a)
    let k := (b-a)/(c-a)
    let z := U ρ
    let C₀ := realLegendreRoot k (U x)/((b-a)⁻¹*Y)
    HasDerivAt (fun t => C₀*((-2/z)/(b-a)*realEllipticPi z⁻¹ (realAmplitude (U t)) k))
      ((x-ρ)⁻¹/Y) x := by
  obtain ⟨hu,hu₁,hk,he⟩ := real_cubic_chart_bounded hab hbc hx
  let u := (x-a)/(b-a)
  let z := (ρ-a)/(b-a)
  let k := (b-a)/(c-a)
  have hb := (sub_pos.mpr hab).ne'
  have hk' := legendre_pos_of_lt_one hu hu₁ hk
  have hz : z ≠ 0 := div_ne_zero (sub_ne_zero.mpr haρ.symm) hb
  have hW : u-z = (x-ρ)/(b-a) := by dsimp [u,z]; rw [sub_div]; ring
  have huz : u ≠ z := sub_ne_zero.mp (hW ▸ div_ne_zero (sub_ne_zero.mpr hxρ) hb)
  have hU : HasDerivAt (fun t => (t-a)/(b-a)) (b-a)⁻¹ x := by
    simpa using ((hasDerivAt_id x).sub_const a).div_const (b-a)
  have hEq : (b-a)⁻¹ ^ 2 * Y^2 = (q*(c-a))*u*(1-u)*(1-k*u) := by
    rw [hs]
    linear_combination q*he
  have hd := (real_legendre_third hu hu₁ hk' hz huz).div_const (b-a)
  have hD := (real_chart_terminal (U := fun t => (t-a)/(b-a)) (x := x)
    (H := (x-ρ)⁻¹) hu hu₁ hk' (mul_pos hq (sub_pos.mpr (hab.trans hbc))) hEq hU
    (hd.congr_deriv (by rw [mul_inv, hW]; simp only [div_eq_mul_inv, mul_inv, inv_inv];
                        field_simp [hb]))).2
  dsimp only
  refine HasDerivAt.congr_of_eventuallyEq hD (Filter.Eventually.of_forall ?_)
  intro t
  dsimp only
  ring

/-- Use the positive-leading affine formula at `-x` with slope `-B`
for a negative-leading cubic; the change of variable also reverses the
sign of the resulting primitive. -/
theorem real_cubic_reflect_affine_primitive {F : ℝ → ℝ} {x A B Y : ℝ}
    (hF : HasDerivAt F ((A+(-B)*(-x))/Y) (-x)) :
    HasDerivAt (fun t => -F (-t)) ((A+B*x)/Y) x := by
  refine ((hF.comp x (hasDerivAt_id x).neg).neg).congr_deriv ?_
  ring

/-- Reflection changes the pole to `-ρ`. Its sign cancels the sign of the
coordinate derivative, so no further sign is needed on the primitive. -/
theorem real_cubic_reflect_pole_primitive {F : ℝ → ℝ} {x ρ Y : ℝ}
    (hF : HasDerivAt F ((-x-(-ρ))⁻¹/Y) (-x)) :
    HasDerivAt (fun t => F (-t)) ((x-ρ)⁻¹/Y) x := by
  refine (hF.comp x (hasDerivAt_id x).neg).congr_deriv ?_
  rw [show -x- -ρ = -(x-ρ) by ring, inv_neg]
  ring

end OSR.RubiExtension.Toolkit
