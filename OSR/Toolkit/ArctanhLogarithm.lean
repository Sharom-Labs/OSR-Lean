module

public import OSR.HeadSemantics

@[expose] public section
noncomputable section

/-! The inverse hyperbolic tangent over `ℝ` as a difference of logarithms. -/

namespace OSR.Rubi.Section07_03_02

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- What the rules with `arctanh` use about it, for ℝ and ℂ. -/
theorem arctanh_eq_half_real_log_sub_log (E : HeadInterpretation ℝ) (u : ℝ) (h : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh u) :
    (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh u = (Real.log (1 + u) - Real.log (1 - u)) / 2 := by
  have h : -1 < u ∧ u < 1 := h
  change Real.artanh u = _
  rw [Real.artanh_eq_half_log ⟨h.1.le, h.2.le⟩, Real.log_div (by linarith) (by linarith)]
  ring

end

end OSR.Rubi.Section07_03_02
