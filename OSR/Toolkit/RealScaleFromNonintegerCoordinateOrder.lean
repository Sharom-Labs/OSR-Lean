module

public import OSR.HeadSemantics
import OSR.Toolkit.LinearCombination

/-! # Real scales determined by the source domain

A visible noninteger power of the integration coordinate forces that coordinate
to be positive. Thus when `(c x)^m` is also visible, its domain already gives the
usual monomial splitting guard: either `m` is integral or `c` is positive.
This uses the domain of the original expressions, not a sign restriction in a
new integrand. -/

public section

namespace OSR.Toolkit
open OSR OSR.FractionalPower

/-- The real power domains imply the sign test for extracting the scale. -/
theorem signed_scale_from_noninteger_coordinate_order (E : HeadInterpretation ℝ)
    {c x m n : ℝ} (hn : ¬ ∃ i : ℤ, n = i) (hN : (PowerExtension.realWithHeads E).powDefined x n)
    (hM : (PowerExtension.realWithHeads E).powDefined (c*x) m) :
    ((∃ i : ℤ, m = i) ∨ 0 < c) ∧ c ≠ 0 := by
  have hx : 0 < x := hN.resolve_right fun h => hn h.2
  refine ⟨?_, left_ne_zero_of_mul ((InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hM)⟩
  rcases hM with h | ⟨_, h⟩
  · exact Or.inr ((mul_pos_iff_of_pos_right hx).mp h)
  · exact Or.inl h

end OSR.Toolkit
