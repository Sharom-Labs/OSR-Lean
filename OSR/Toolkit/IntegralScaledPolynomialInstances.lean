module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.GDelta.MetrizableSpace

@[expose] public section
noncomputable section

/-! # Sample parameters for scaled polynomial rewritings -/

namespace OSR.Toolkit

open Filter Topology

def scaledPolynomialEnv (s : String) : ℂ := if s = "a" then 3 else if s = "n2" then 2 else 1

/-- The sample at `-2` stays away from zeros of the source monomial and
of any polynomial that is nonzero there. -/
theorem scaled_polynomial_sample_near {f : ℂ → ℂ} (hf : Continuous f) (h : f (-2) ≠ 0) :
    ∀ᶠ x in 𝓝 (-2 : ℂ), x ≠ 0 ∧ f x ≠ 0 :=
  (continuous_id.continuousAt.eventually_ne (by norm_num)).and (hf.continuousAt.eventually_ne h)

end OSR.Toolkit
