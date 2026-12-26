module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.GDelta.MetrizableSpace
import OSR.Core.Calculus
import OSR.Toolkit.BranchCutOpenMap
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Section 4.1.6: a counterexample at the angle π, on the branch cut of the logarithm of cos + sin. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `a = d = 0`, `b = c = e = B = 1`, `C = -1`, with `A` as given. -/
def Section04_01_06.sampleWithPhasePi {𝕜 : Type} [NontriviallyNormedField 𝕜] (A : 𝕜) (s : String) : 𝕜 :=
  if s = "A" then A else if s = "C" then -1 else if s = "a" ∨ s = "d" then 0 else 1

theorem Section04_01_06.eventually_cos_add_sin_ne_zero_near_pi_real : ∀ᶠ v : ℝ in 𝓝 Real.pi, Real.cos v + Real.sin v ≠ 0 :=
  (by fun_prop : ContinuousAt (fun v : ℝ => Real.cos v + Real.sin v) Real.pi).eventually_ne (by simp)

theorem Section04_01_06.eventually_cos_add_sin_ne_zero_near_pi_complex : ∀ᶠ v : ℂ in 𝓝 (Real.pi : ℂ), Complex.cos v + Complex.sin v ≠ 0 :=
  (by fun_prop : ContinuousAt (fun v : ℂ => Complex.cos v + Complex.sin v) (Real.pi : ℂ)).eventually_ne
    (by simp)

/-- A multiple of `ln(cos x + sin x)` jumps at `x = π`, where `cos x + sin x = -1`. -/
theorem Section04_01_06.not_continuousAt_add_log_cos_add_sin_pi {f : ℂ → ℂ} {k : ℂ} (hk : k ≠ 0) (hf : ContinuousAt f (Real.pi : ℂ)) :
    ¬ ContinuousAt (fun v => f v + k * Complex.log (Complex.cos v + Complex.sin v)) (Real.pi : ℂ) := by
  intro h
  have hs := (Complex.hasStrictDerivAt_cos (Real.pi : ℂ)).fun_add (Complex.hasStrictDerivAt_sin (Real.pi : ℂ))
  refine Section01_01_01_01.not_continuousAt_log_of_neg_real_value hs (by simp) (by simp) (by simp) ?_
  refine ((h.sub hf).const_mul k⁻¹).congr (.of_forall fun v => ?_)
  simp only [Pi.sub_apply, add_sub_cancel_left]
  field_simp

end

end OSR.Rubi
