module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import OSR.Toolkit.ComposedReductionSlopes

@[expose] public section

namespace OSR.Toolkit.ComposedReductionSlopes

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- In the weighted recurrence, the slope of the composed factor and the stationarity
of the coefficient are forced by the printed result. The raised affine weight is
nonzero at every ordinary source point. -/
theorem weighted_slopes_of_arbitrary_residual_constant
    {V C W : 𝕜 → 𝕜} {t w j : 𝕜} (hW : HasDerivAt W w t) (hW0 : W t ≠ 0)
    (h : ∀ P : 𝕜 → 𝕜, HasDerivAt P j t →
      HasDerivAt (fun v => W v * V v + C v * P v) (w * V t) t) :
    HasDerivAt C 0 t ∧ HasDerivAt V (-(C t * j) / W t) t := by
  let P (v : 𝕜) := (v - t) * j
  have hP : HasDerivAt P j t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).sub_const t).mul_const j
  obtain ⟨hC, hA⟩ := slopes_of_arbitrary_residual_constant hP (fun k => h _ (hP.add_const k))
  refine ⟨hC, ((hA.div hW hW0).congr_deriv ?_).congr_of_eventuallyEq ?_⟩
  · field_simp
    ring
  · exact (hW.continuousAt.eventually_ne hW0).mono fun v hv => (mul_div_cancel_left₀ _ hv).symm

/-- In shared integration by parts, choose the first primitive to have value one
at the test point. Varying the second primitive's constant forces stationarity
of its coefficient, and then the slope of the factor multiplying the first primitive. -/
theorem shared_slopes_of_arbitrary_residual_constant
    {V C : 𝕜 → 𝕜} {t w j : 𝕜}
    (h : ∀ P Q : 𝕜 → 𝕜, HasDerivAt P w t → HasDerivAt Q (P t * j) t →
      HasDerivAt (fun v => V v * P v + C v * Q v) (w * V t) t) :
    HasDerivAt C 0 t ∧ HasDerivAt V (-(C t * j)) t := by
  let P (v : 𝕜) := 1 + (v - t) * w
  let Q (v : 𝕜) := (v - t) * j
  have hp : P t = 1 := by simp [P]
  have hP : HasDerivAt P w t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).sub_const t).mul_const w).const_add 1
  have hQ : HasDerivAt Q j t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).sub_const t).mul_const j
  obtain ⟨hC, hA⟩ := slopes_of_arbitrary_residual_constant hQ (fun k =>
    h P (fun v => Q v + k) hP (by rw [hp, one_mul]; exact hQ.add_const k))
  have hp0 : P t ≠ 0 := hp.trans_ne one_ne_zero
  refine ⟨hC, ((hA.div hP hp0).congr_deriv ?_).congr_of_eventuallyEq ?_⟩
  · rw [hp]
    ring
  · exact (hP.continuousAt.eventually_ne hp0).mono fun v hv => (mul_div_cancel_right₀ _ hv).symm

end OSR.Toolkit.ComposedReductionSlopes
