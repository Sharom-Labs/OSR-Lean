module

public import OSR.Toolkit.QuadraticBinomialRuleCopies

@[expose] public section
noncomputable section

/-! # Section 1.1.2.1: if the integrand is defined near a point, its exponent is an integer. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem Section01_01_02_01.exists_int_p_of_integrand_eventually_defined (env : String → ℝ) (t : ℝ)
    (src : ∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" v) rubi01_01_02_01Rule005QuadraticBinomialPowerReductionCopy.body) :
    ∃ j, intValue? (env "p")=some j := by
  obtain ⟨_,_,j,h,_⟩ := src.self_of_nhds
  exact ⟨j,h⟩

end

end OSR.Rubi
