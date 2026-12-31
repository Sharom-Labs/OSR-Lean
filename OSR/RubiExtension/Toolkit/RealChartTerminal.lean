module

public import OSR.RubiExtension.Toolkit.SplitQuartic
public import OSR.RubiExtension.Toolkit.LegendreReal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import OSR.Toolkit.Hypergeometric3F2Calc

@[expose] public section

/-! # Orienting the real Legendre terminals

The derivative of the coordinate can be negative. The scale is signed by
that derivative and by the input sheet, not by the leading coefficient of
the curve alone. The square of the scale is fixed by the chart identity.
-/
namespace OSR.RubiExtension.Toolkit

open OSR.Heads Filter Topology

/-- Use a signed constant to transport a terminal in a real chart. The
three Legendre kernels are obtained by using `H = 1`, `H = u`, or
`H = 1/(u-z)` at the point. -/
theorem real_chart_terminal {U G : ℝ → ℝ} {x k d A Y H : ℝ}
    (hu : 0 < U x) (hu₁ : U x < 1) (hk : 0 < 1-k*U x) (hA : 0 < A)
    (he : d^2 * Y^2 = A * U x * (1-U x) * (1-k*U x))
    (hU : HasDerivAt U d x) (hG : HasDerivAt G (H / realLegendreRoot k (U x)) (U x)) :
    let C := realLegendreRoot k (U x)/(d*Y)
    C^2 = A⁻¹ ∧ HasDerivAt (fun t => C * G (U t)) (H/Y) x := by
  dsimp only
  have hR : realLegendreRoot k (U x) ≠ 0 := mul_ne_zero
    (mul_ne_zero (Real.sqrt_pos.mpr hu).ne' (Real.sqrt_pos.mpr (sub_pos.mpr hu₁)).ne')
    (Real.sqrt_pos.mpr hk).ne'
  have hpos := mul_pos (mul_pos (mul_pos hA hu) (sub_pos.mpr hu₁)) hk
  have hd : d ≠ 0 := by rintro rfl; simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero] at he; exact hpos.ne' he.symm
  have hY : Y ≠ 0 := by rintro rfl; simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero] at he; exact hpos.ne' he.symm
  have hk₂ : 0 < 1-U x*k := by simpa only [mul_comm] using hk
  constructor
  · rw [div_pow, mul_pow (d), he]
    dsimp [realLegendreRoot]
    rw [mul_pow, mul_pow, Real.sq_sqrt hu.le, Real.sq_sqrt (sub_pos.mpr hu₁).le, Real.sq_sqrt hk.le]
    field_simp [hA.ne', hu.ne', (sub_pos.mpr hu₁).ne', hk.ne', hk₂.ne']
  · have hdG : HasDerivAt (fun t => G (U t)) (H / realLegendreRoot k (U x) * d) x :=
      HasDerivAt.comp x hG hU
    refine (hdG.const_mul (realLegendreRoot k (U x)/(d*Y))).congr_deriv ?_
    field_simp [hd, hY, hR, (Real.sqrt_pos.mpr hk₂).ne']

/-- Fix the scale on the entire part of a real chart with the same
orientation. In particular the scale need not be recomputed pointwise. -/
theorem real_chart_scale_eq {u k A d Y : ℝ}
    (hu : 0 < u) (hu₁ : u < 1) (hk : 0 < 1-k*u) (hA : 0 < A) (hdY : d*Y ≠ 0)
    (he : d^2 * Y^2 = A * u * (1-u) * (1-k*u)) :
    realLegendreRoot k u/(d*Y) = (if 0 < d*Y then 1 else -1)/Real.sqrt A := by
  have hR : 0 < realLegendreRoot k u :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr (sub_pos.mpr hu₁)))
      (Real.sqrt_pos.mpr hk)
  have hsq : (Real.sqrt A * realLegendreRoot k u)^2 = (d*Y)^2 := by
    rw [mul_pow, Real.sq_sqrt hA.le, mul_pow d, he]
    dsimp only [realLegendreRoot]
    rw [mul_pow, mul_pow, Real.sq_sqrt hu.le, Real.sq_sqrt (sub_pos.mpr hu₁).le, Real.sq_sqrt hk.le]
    ring
  have hh : Real.sqrt A * realLegendreRoot k u = |d*Y| := by
    rw [← sq_abs (d*Y)] at hsq
    exact (sq_eq_sq₀ (mul_pos (Real.sqrt_pos.mpr hA) hR).le (abs_nonneg _)).mp hsq
  by_cases h : 0 < d*Y
  · rw [abs_of_pos h] at hh
    rw [ite_eq_left h]
    apply (div_eq_div_iff hdY (Real.sqrt_pos.mpr hA).ne').mpr
    simpa only [one_mul, mul_comm (realLegendreRoot k u)] using hh
  · rw [abs_of_nonpos (le_of_not_gt h)] at hh
    rw [ite_eq_right h]
    apply (div_eq_div_iff hdY (Real.sqrt_pos.mpr hA).ne').mpr
    simpa only [neg_mul, one_mul, mul_comm (realLegendreRoot k u)] using hh

/-- The orientation coefficient is constant on the germ of the chart. -/
theorem real_chart_scale_locally_constant {U D Y : ℝ → ℝ} {x k A : ℝ}
    (hU : ContinuousAt U x) (hD : ContinuousAt D x) (hY : ContinuousAt Y x) (hA : 0 < A)
    (he : ∀ᶠ t in 𝓝 x, 0 < U t ∧ U t < 1 ∧ 0 < 1-k*U t ∧
      D t^2 * Y t^2 = A * U t * (1-U t) * (1-k*U t)) :
    ∀ᶠ t in 𝓝 x, realLegendreRoot k (U t)/(D t*Y t) = realLegendreRoot k (U x)/(D x*Y x) := by
  have hden : D x * Y x ≠ 0 := by
    obtain ⟨h₀, h₁, hk, h⟩ := he.self_of_nhds
    have hp := mul_pos (mul_pos (mul_pos hA h₀) (sub_pos.mpr h₁)) hk
    rw [← h, ← mul_pow] at hp
    exact pow_ne_zero_iff two_ne_zero |>.1 hp.ne'
  have hR : ContinuousAt (fun t => realLegendreRoot k (U t)) x := by
    dsimp [realLegendreRoot]
    exact (hU.sqrt.mul ((continuousAt_const.sub hU).sqrt)).mul
      ((continuousAt_const.sub (continuousAt_const.mul hU)).sqrt)
  refine OSR.Toolkit.eventually_eq_of_sq (hR.div (hD.mul hY) hden) ?_ (inv_ne_zero hA.ne')
  filter_upwards [he] with t ⟨h₀, h₁, hk, h⟩
  rw [div_pow, mul_pow (D t), h]
  dsimp [realLegendreRoot]
  rw [mul_pow, mul_pow, Real.sq_sqrt h₀.le, Real.sq_sqrt (sub_pos.mpr h₁).le, Real.sq_sqrt hk.le]
  have hk₂ : 0 < 1-U t*k := by simpa only [mul_comm] using hk
  field_simp [hA.ne', h₀.ne', (sub_pos.mpr h₁).ne', hk.ne', hk₂.ne']

end OSR.RubiExtension.Toolkit
