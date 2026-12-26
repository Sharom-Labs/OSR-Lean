module

public import OSR.HeadSemantics
public import OSR.Toolkit.QuarticRootFactors
import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A nonconstant analytic radicand defined for the principal square root near `t` does not
vanish there: an open image at zero would contain negative reals. -/
theorem complex_radicand_ne_zero_of_defined_near (E : HeadInterpretation ℂ) {V : ℂ → ℂ} {t : ℂ}
    (hV : AnalyticAt ℂ V t) (hconst : ¬ ∀ᶠ v in 𝓝 t, V v = V t)
    (hR : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (V v) 2) :
    V t ≠ 0 := by
  rcases hV.eventually_constant_or_nhds_le_map_nhds with h | h
  · exact (hconst h).elim
  intro hz
  rw [hz] at h
  have hm : {v : ℂ | v ∈ Complex.slitPlane ∨ v = 0} ∈ 𝓝 (0 : ℂ) := h (hR.mono fun v hv => (complex_root_two_defined_iff E _).1 hv)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hm
  have hb' : (-((r/2 : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hm' := hb hb'
  change (-((r/2 : ℝ) : ℂ)) ∈ Complex.slitPlane ∨ (-((r/2 : ℝ) : ℂ)) = 0 at hm'
  rw [← Complex.ofReal_neg, Complex.ofReal_mem_slitPlane, Complex.ofReal_eq_zero] at hm'
  rcases hm' with hm' | hm' <;> linarith

theorem sine_affine_not_locally_constant {e f t : ℂ} (hf : f ≠ 0) :
    ¬(∀ᶠ v in 𝓝 t, Complex.sin (e + f*v) = Complex.sin (e + f*t)) := by
  intro h
  have d (v : ℂ) : HasDerivAt (fun x => Complex.sin (e+f*x)) (Complex.cos (e+f*v)*f) v :=
    (Complex.hasDerivAt_sin _).comp v (by simpa using ((hasDerivAt_id' _).const_mul f).const_add e)
  have hc : ∀ᶠ v in 𝓝 t, Complex.cos (e+f*v) = 0 := h.eventually_nhds.mono fun v hv =>
    (mul_eq_zero.mp ((d v).unique ((hasDerivAt_const v _).congr_of_eventuallyEq hv))).resolve_right hf
  have dc : HasDerivAt (fun x => Complex.cos (e+f*x)) (-Complex.sin (e+f*t)*f) t :=
    (Complex.hasDerivAt_cos _).comp t (by simpa using ((hasDerivAt_id' _).const_mul f).const_add e)
  have hs := (mul_eq_zero.mp (dc.unique ((hasDerivAt_const t _).congr_of_eventuallyEq hc))).resolve_right hf
  simpa [hc.self_of_nhds, neg_eq_zero.mp hs] using Complex.sin_sq_add_cos_sq (e+f*t)

/-- A nonconstant affine function of the sine cannot have a radical zero in a complex
neighborhood where its square root is defined. -/
theorem complex_affine_sine_radicand_ne_zero (E : HeadInterpretation ℂ) {a b e f t : ℂ}
    (hb : b ≠ 0) (hf : f ≠ 0)
    (hR : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined
      (a + b * Complex.sin (e+f*v)) 2) : a + b * Complex.sin (e+f*t) ≠ 0 := by
  refine complex_radicand_ne_zero_of_defined_near E (V := fun v => a + b * Complex.sin (e+f*v))
    (analyticAt_const.add (analyticAt_const.mul (Complex.analyticAt_sin.comp (by fun_prop)))) ?_ hR
  intro h
  exact sine_affine_not_locally_constant (e := e) hf (h.mono fun _ hv => mul_left_cancel₀ hb (add_left_cancel hv))

end OSR.Toolkit
