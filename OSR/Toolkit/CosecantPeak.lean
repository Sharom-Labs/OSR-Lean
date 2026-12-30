module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.GDelta.MetrizableSpace

@[expose] public section

namespace OSR.Toolkit

open Filter Topology

/-- Cosecant is positive near the real phase π/2. -/
theorem real_reciprocal_near_peak : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < Real.sin (Real.pi / 2 + x) :=
  (Real.continuous_sin.comp (continuous_const.add continuous_id)).continuousAt.eventually
    (lt_mem_nhds (by simp))

/-- At the complex phase π/2, a shifted cosecant stays in the slit plane if its value at the phase does. -/
theorem complex_reciprocal_near_peak (a : ℂ) (ha : a + 1 ∈ Complex.slitPlane) : ∀ᶠ x in 𝓝 (0 : ℂ),
    Complex.sin ((Real.pi : ℂ) / 2 + x) ≠ 0 ∧
    (Complex.sin ((Real.pi : ℂ) / 2 + x))⁻¹ ∈ Complex.slitPlane ∧
    a + (Complex.sin ((Real.pi : ℂ) / 2 + x))⁻¹ ∈ Complex.slitPlane := by
  have hs : Continuous (fun x : ℂ => Complex.sin ((Real.pi : ℂ) / 2 + x)) :=
    Complex.continuous_sin.comp (continuous_const.add continuous_id)
  have h0 : Complex.sin ((Real.pi : ℂ) / 2 + 0) ≠ 0 := by simp
  have hi := hs.continuousAt.inv₀ h0
  exact hs.continuousAt.eventually_ne h0 |>.and <|
    (hi.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.mem_slitPlane_iff]))).and
      ((continuousAt_const.add hi).eventually (Complex.isOpen_slitPlane.mem_nhds (by simpa using ha)))

end OSR.Toolkit
