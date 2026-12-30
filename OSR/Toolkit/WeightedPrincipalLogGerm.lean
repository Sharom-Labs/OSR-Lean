module

public import OSR.Toolkit.BranchCutOpenMap
public import Mathlib.Analysis.Analytic.Basic
import OSR.Toolkit.JumpNoAntiderivative
import OSR.Toolkit.LogarithmCutValues
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! # Logarithm jumps and local complex primitives -/
namespace OSR.Toolkit
open Filter Topology

private theorem weighted_log_cut_discontinuous_of_open {f a b : ℂ → ℂ} {t : ℂ}
    (hopen : 𝓝 (f t) ≤ map f (𝓝 t)) (hre : (f t).re < 0) (him : (f t).im = 0)
    (ha : ContinuousAt a t) (han : a t ≠ 0) (hb : ContinuousAt b t) :
    ¬ ContinuousAt (fun z => a z * Complex.log (f z) + b z) t := by
  intro hc
  apply OSR.CalculusAudit.not_continuousAt_log_of_neg_real hre him
  have hlog : ContinuousAt (fun z => Complex.log (f z)) t := by
    refine ((hc.sub hb).div ha han).congr_of_eventuallyEq ?_
    filter_upwards [ha.eventually_ne han] with z hz
    change Complex.log (f z) = (a z * Complex.log (f z) + b z - b z) / a z
    field_simp [hz]; ring
  have hm : Tendsto Complex.log (map f (𝓝 t)) (𝓝 (Complex.log (f t))) :=
    (Filter.tendsto_map'_iff).2 hlog
  exact hm.mono_left hopen

/-- Multiplication by a continuous, nonzero factor and addition of a
continuous primitive cannot remove a transverse logarithm jump. -/
theorem weighted_log_cut_discontinuous {f a b : ℂ → ℂ} {t f' : ℂ}
    (hf : HasStrictDerivAt f f' t) (hf' : f' ≠ 0)
    (hre : (f t).re < 0) (him : (f t).im = 0)
    (ha : ContinuousAt a t) (han : a t ≠ 0) (hb : ContinuousAt b t) :
    ¬ ContinuousAt (fun z => a z * Complex.log (f z) + b z) t := by
  apply weighted_log_cut_discontinuous_of_open _ hre him ha han hb
  rw [hf.map_nhds_eq hf']

private theorem no_local_primitive_of_discontinuous {g : ℂ → ℂ} {t : ℂ}
    (hg : ¬ ContinuousAt g t) (F : ℂ → ℂ) :
    ¬ (∀ᶠ z in 𝓝 t, HasDerivAt F (g z) z) :=
  fun hF => no_antiderivative_of_not_continuousAt hg ⟨F, hF⟩

/-- A transverse logarithm jump cannot be repaired by changing the primitive:
a complex derivative on a neighborhood is continuous there. -/
theorem weighted_log_cut_no_local_primitive {f a b : ℂ → ℂ} {t f' : ℂ}
    (hf : HasStrictDerivAt f f' t) (hf' : f' ≠ 0)
    (hre : (f t).re < 0) (him : (f t).im = 0)
    (ha : ContinuousAt a t) (han : a t ≠ 0) (hb : ContinuousAt b t)
    (F : ℂ → ℂ) :
    ¬ (∀ᶠ z in 𝓝 t, HasDerivAt F (a z * Complex.log (f z) + b z) z) :=
  no_local_primitive_of_discontinuous (weighted_log_cut_discontinuous hf hf' hre him ha han hb) F

/-- An analytic logarithm argument on the cut rules out a local primitive
unless it is constant near the point. A critical point of a nonconstant
analytic argument does not remove the jump. -/
theorem weighted_log_cut_no_local_primitive_of_analytic {f a b : ℂ → ℂ} {t : ℂ}
    (hf : AnalyticAt ℂ f t) (hn : ¬ (∀ᶠ z in 𝓝 t, f z = f t))
    (hre : (f t).re < 0) (him : (f t).im = 0)
    (ha : ContinuousAt a t) (han : a t ≠ 0) (hb : ContinuousAt b t)
    (F : ℂ → ℂ) :
    ¬ (∀ᶠ z in 𝓝 t, HasDerivAt F (a z * Complex.log (f z) + b z) z) :=
  no_local_primitive_of_discontinuous (weighted_log_cut_discontinuous_of_open
    (hf.eventually_constant_or_nhds_le_map_nhds_aux.resolve_left hn) hre him ha han hb) F

/-- Exact local primitive coverage for a weighted principal logarithm of a
nonzero analytic germ. The weight is analytic and nonzero at the point;
adding an analytic term does not change which cut points are admissible. -/
theorem weighted_log_local_primitive_iff {f a b : ℂ → ℂ} {t : ℂ}
    (hf : AnalyticAt ℂ f t) (hf0 : f t ≠ 0)
    (ha : AnalyticAt ℂ a t) (ha0 : a t ≠ 0) (hb : AnalyticAt ℂ b t) :
    (∃ F : ℂ → ℂ, ∀ᶠ z in 𝓝 t,
      HasDerivAt F (a z * Complex.log (f z) + b z) z) ↔
      f t ∈ Complex.slitPlane ∨ (∀ᶠ z in 𝓝 t, f z = f t) := by
  constructor
  · rintro ⟨F, hF⟩
    by_contra h
    obtain ⟨hs, hconst⟩ := not_or.mp h
    have hcut : ¬ (0 < (f t).re ∨ (f t).im ≠ 0) := hs
    have him : (f t).im = 0 := not_not.mp (not_or.mp hcut).2
    have hre : (f t).re < 0 := lt_of_le_of_ne (le_of_not_gt (not_or.mp hcut).1) fun he =>
      hf0 (Complex.ext (by simpa using he) (by simpa using him))
    exact weighted_log_cut_no_local_primitive_of_analytic hf hconst hre him
      ha.continuousAt ha0 hb.continuousAt F hF
  · intro h
    have hlog : AnalyticAt ℂ (fun z => Complex.log (f z)) t := by
      rcases h with hs | hc
      · exact hf.clog hs
      · apply (analyticAt_const (v := Complex.log (f t))).congr
        exact hc.mono fun _ hz => (congrArg Complex.log hz).symm
    have hD := (((ha.mul hlog).add hb).eventually_analyticAt).mono fun _ h => h.differentiableAt
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hD
    have hd : DifferentiableOn ℂ (fun z => a z * Complex.log (f z) + b z) (Metric.ball t r) :=
      fun z hz => (hball z hz).differentiableWithinAt
    obtain ⟨F, hF⟩ := hd.isExactOn_ball
    have hNear : ∀ᶠ z in 𝓝 t, z ∈ Metric.ball t r := Metric.ball_mem_nhds t hr
    exact ⟨F, hNear.mono fun z hz => hF z hz⟩


end OSR.Toolkit
