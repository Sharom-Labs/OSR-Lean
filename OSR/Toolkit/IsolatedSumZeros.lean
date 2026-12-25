module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ExcludedPoints

@[expose] public section

/-!
# Isolated zeros of a sum of a cosine and a sine
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The zeros of `c cos u + d sin u` with `c² + d² ≠ 0` are isolated. -/
theorem eventually_mul_cos_add_mul_sin_ne_zero {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {c d e f : 𝕜}
    (h : c ^ 2 + d ^ 2 ≠ 0) (hf : f ≠ 0) (t : 𝕜) :
    ∀ᶠ v in 𝓝[≠] t, c * I.cos (e + f * v) + d * I.sin (e + f * v) ≠ 0 := by
  have hp : HasDerivAt (fun v => e + f * v) f t := by simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  by_cases h0 : c * I.cos (e + f * t) + d * I.sin (e + f * t) = 0
  · refine eventually_ne_zero_of_hasDerivAt ((((L.fn.cos _).comp t hp).const_mul c).add (((L.fn.sin _).comp t hp).const_mul d)) fun _ h1 => h ?_
    have h2 : -c * I.sin (e + f * t) + d * I.cos (e + f * t) = 0 := by
      refine mul_left_cancel₀ hf ?_
      linear_combination h1
    have q := L.fn.sq (e + f * t)
    linear_combination (c * I.cos (e + f * t) + d * I.sin (e + f * t)) * h0 +
      (-c * I.sin (e + f * t) + d * I.cos (e + f * t)) * h2 - (c ^ 2 + d ^ 2) * q
  · refine nhdsWithin_le_nhds (ContinuousAt.eventually_ne ?_ h0)
    exact (((((L.fn.cos _).comp t hp).const_mul c).add (((L.fn.sin _).comp t hp).const_mul d))).continuousAt

end OSR.Toolkit
