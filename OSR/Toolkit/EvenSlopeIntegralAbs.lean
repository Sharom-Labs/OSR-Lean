module

public import OSR.Toolkit.IntegralFunctions
import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section

/-! Evaluating an integral of an even numerator divided by its argument at the
absolute value gives the corresponding real primitive on both half-lines. -/

namespace OSR.Toolkit

open OSR

/-- If `G' u * u = f u` for `u > 0` and `f` is even, then `G ∘ abs` has
logarithmic slope numerator `f` at every nonzero real point. -/
theorem exists_hasDerivAt_abs_mul_eq_of_even {G f : ℝ → ℝ}
    (hG : ∀ u : ℝ, 0 < u → ∃ k, HasDerivAt G k u ∧ k * u = f u)
    (he : Function.Even f) {z : ℝ} (hz : z ≠ 0) :
    ∃ k, HasDerivAt (fun u => G |u|) k z ∧ k * z = f z := by
  obtain ⟨k, hk, hs⟩ := hG |z| (abs_pos.mpr hz)
  refine ⟨_, hk.comp z (hasDerivAt_abs hz), ?_⟩
  rw [mul_assoc, sign_mul_self, hs]
  rcases lt_or_gt_of_ne hz with h | h
  · rw [abs_of_neg h, he]
  · rw [abs_of_pos h]

/-- Interpret one point head with the absolute value of every argument. This is
only a proof adapter for inserting `Abs` in an explicit result expression. -/
noncomputable def absArgumentsOf (E : HeadInterpretation ℝ) (name : OpenMathSymbol) : HeadInterpretation ℝ :=
  { E with
    head := fun s xs => E.head s (if s = name then xs.map abs else xs)
    headDefined := fun s xs => E.headDefined s (if s = name then xs.map abs else xs) }

/-- Adapting a head leaves the derivative data for all other heads unchanged. -/
theorem IntegralFunctionDerivativeLaws.of_abs_arguments_other {E : HeadInterpretation ℝ}
    {target name : OpenMathSymbol} {G f : ℝ → ℝ} {D : Set ℝ}
    (L : IntegralFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) name G f D)
    (hne : name ≠ target) :
    IntegralFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation (absArgumentsOf E target))
      name G f D := by
  refine ⟨fun z => ?_, fun z => ?_, L.deriv⟩
  · simpa [absArgumentsOf, FieldInterpretation.withHeadInterpretation, hne] using L.head z
  · simpa [absArgumentsOf, FieldInterpretation.withHeadInterpretation, hne] using L.dom z

/-- The derivative data for the adapted head use both nonzero real half-lines. -/
theorem IntegralFunctionDerivativeLaws.of_abs_arguments {E : HeadInterpretation ℝ}
    {name : OpenMathSymbol} {G f : ℝ → ℝ}
    (L : IntegralFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) name G f (Set.Ioi 0))
    (he : Function.Even f) :
    IntegralFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation (absArgumentsOf E name))
      name (fun u => G |u|) f {u | u ≠ 0} := by
  refine ⟨fun z => ?_, fun z => ?_, fun z hz => exists_hasDerivAt_abs_mul_eq_of_even L.deriv he hz⟩
  · simpa [absArgumentsOf, FieldInterpretation.withHeadInterpretation] using L.head |z|
  · simpa [absArgumentsOf, FieldInterpretation.withHeadInterpretation, abs_pos] using L.dom |z|

end OSR.Toolkit
