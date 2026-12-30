module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.NormNum
import OSR.RubiExtension.Chapter04.Section04_07.Coverage

/-! # Domain examples for two-angle coverage -/

namespace OSR.RubiExtension

open Filter Topology

/-- A positive-power zero is permitted; neither `sin 0` nor `cos 0` is
subject to a nonzero assumption. The second angle has the opposite slope. -/
example : ∃ F : ℝ → ℝ, ∀ᶠ y in 𝓝 (0 : ℝ),
    HasDerivAt F (Real.sin y ^ (3 : ℤ) * Real.cos (1-y) ^ (2 : ℤ)) y := by
  have H := two_angle_circular_real .sin .cos 0 1 1 (-1) 0 3 2 (Or.inr rfl)
    (Eventually.of_forall fun _ => ⟨trivial, trivial, Or.inr (by decide), Or.inr (by decide)⟩)
  simpa [AnglePair.head, circularReal, sub_eq_add_neg] using H

/-- A constant reciprocal head uses the stationary dispatch, not division by slope. -/
example : ∃ F : ℝ → ℝ, ∀ᶠ y in 𝓝 (0 : ℝ),
    HasDerivAt F ((Real.cosh 2)⁻¹ * Real.sinh 3) y := by
  have H := two_angle_hyperbolic_real .sec .sin 2 0 3 0 0 1 1 (Or.inl rfl)
    (Eventually.of_forall fun y => by
      refine ⟨?_, trivial, Or.inr (by decide), Or.inr (by decide)⟩
      change Real.cosh (2+0*y) ≠ 0
      exact (Real.cosh_pos _).ne')
  simpa [AnglePair.head, hyperbolicReal] using H

/-- There is a genuinely mixed hyperbolic two-denominator case even though
that class was absent from the Part 1 work set. -/
example : LocalPrimitive (fun y : ℝ => (Real.sinh (1+y))⁻¹ * (Real.cosh y)⁻¹) 0 := by
  have H := hyperbolicReal_calculus.integrate_two_ordered .sine .cosine 1 1 0 0 (by norm_num)
    (-1) (-1) 0 0
    (.inl (by change Real.sinh (1+1*0) ≠ 0; rw [Real.sinh_ne_zero]; norm_num))
    (.inl (by change Real.cosh (0+1*0) ≠ 0; exact (Real.cosh_pos _).ne'))
  simpa [AnglePair.orderedPower, AnglePair.base, hyperbolicReal] using H

end OSR.RubiExtension
