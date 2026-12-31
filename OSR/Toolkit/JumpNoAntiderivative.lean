module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue


@[expose] public section

/-!
# No antiderivative near a jump

The notes on branch cuts use this: where an integrand jumps across a cut, no formula for its
integral can
hold near a point of the cut, so leaving the cut out is necessary there. That a particular integrand
jumps
is checked separately.
-/

namespace OSR.Toolkit

open Filter Topology

/-- Over ℂ, a function that has an antiderivative near `t` is continuous at `t`. -/
theorem continuousAt_of_antiderivative {F f : ℂ → ℂ} {t : ℂ}
    (h : ∀ᶠ v in 𝓝 t, HasDerivAt F (f v) v) : ContinuousAt f t := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  have hD : DifferentiableOn ℂ F (Metric.ball t r) := fun v hv =>
    (hb v hv).differentiableAt.differentiableWithinAt
  have ha := (hD.analyticAt (Metric.ball_mem_nhds t hr)).deriv.continuousAt
  exact ha.congr (h.mono fun v hv => hv.deriv)

/-- Over ℂ, a function that is not continuous at `t` has no antiderivative near `t`. -/
theorem no_antiderivative_of_not_continuousAt {f : ℂ → ℂ} {t : ℂ} (h : ¬ContinuousAt f t) :
    ¬∃ F : ℂ → ℂ, ∀ᶠ v in 𝓝 t, HasDerivAt F (f v) v :=
  fun ⟨_, hF⟩ => h (continuousAt_of_antiderivative hF)

/-- A derivative prescribed throughout a real neighborhood cannot differ from
another derivative only at the center of that neighborhood. -/
theorem eq_derivative_of_agree_right_real {F G f g : ℝ → ℝ} {t : ℝ}
    (hF : ∀ᶠ v in 𝓝 t, HasDerivAt F (f v) v)
    (hG : ∀ᶠ v in 𝓝 t, HasDerivAt G (g v) v)
    (hfg : f =ᶠ[𝓝[>] t] g) : f t = g t := by
  let H := fun v => F v - G v
  have hH : ∀ᶠ v in 𝓝 t, HasDerivAt H (f v - g v) v :=
    (hF.and hG).mono fun _ ⟨hF, hG⟩ => hF.sub hG
  have hRight : ∀ᶠ v in 𝓝[>] t, HasDerivAt H 0 v := by
    filter_upwards [hH.filter_mono nhdsWithin_le_nhds, hfg] with v hv he
    rwa [he, sub_self] at hv
  obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hRight
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hH
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.1 hH.self_of_nhds).2
  have heq : (slope H t) =ᶠ[𝓝[>] t] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT htu, Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds t hr)] with v hv hvb
    have hc : ContinuousOn H (Set.Icc t v) := by
      intro w hw
      apply (hball w ?_).continuousAt.continuousWithinAt
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hw.1)] at ⊢
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hv.1.le)] at hvb
      linarith [hw.2]
    have hd : ∀ w ∈ Set.Ioo t v, DifferentiableAt ℝ H w :=
      fun w hw => (hu ⟨hw.1, hw.2.trans hv.2⟩).differentiableAt
    obtain ⟨w, hw, h⟩ := exists_deriv_eq_slope' H hv.1 hc (fun w hw => (hd w hw).differentiableWithinAt)
    exact h.symm.trans (hu ⟨hw.1, hw.2.trans hv.2⟩).deriv
  have hz := tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds
  exact sub_eq_zero.mp hz

end OSR.Toolkit
