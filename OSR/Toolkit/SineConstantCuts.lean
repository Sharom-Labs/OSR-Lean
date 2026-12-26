module

public import OSR.Toolkit.BranchCuts
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.OffCutWeights
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Constant sine radicands and branch-cut thinness -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A noninteger half-power of a constant is defined only off its cut. -/
theorem slit_plane_of_half_power_defined (E : HeadInterpretation ℂ) (z : ℂ) (env : String → ℂ)
    (h : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "z" z) (.pow (.var "z") (.pow (.int 2) (.int (-1))))) :
    z ∈ Complex.slitPlane := by
  read_rule at h
  simp only [Function.update_self, PowerExtension.complexWithHeads, Complex.cpow_neg_one] at h
  have hn : ∀ j : ℤ, (1 / 2 : ℂ) ≠ j := by
    simpa [div_eq_mul_inv] using (not_integer 1 2 (by decide) (by norm_num))
  norm_num at h
  rcases h with ⟨j, hj, _⟩ | (hh | ⟨_, j, hj⟩)
  · exact (hn j (((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hj)).elim
  · exact hh
  · exact (hn j hj).elim

/-- An affine sine either varies or is constant off the cut. -/
theorem sine_affine_varies_or_slit (a b e f t : ℂ)
    (h : (b ≠ 0 ∧ f ≠ 0) ∨ (b * f = 0 ∧ a + b * Complex.sin e ∈ Complex.slitPlane)) :
    HasNonzeroDerivativeNear t (fun v => a + b * Complex.sin (e + f * v)) ∨
      (∀ᶠ v in 𝓝 t, a + b * Complex.sin (e + f * v) ∈ Complex.slitPlane) := by
  rcases h with ⟨hb, hf⟩ | ⟨hb, hs⟩
  · exact .inl ((((hasNonzeroDerivativeNear_sin e hf t).const_mul hb).const_add a))
  · exact .inr (.of_forall fun v => by
      rcases mul_eq_zero.mp hb with rfl | rfl <;> simpa using hs)

end OSR.Toolkit
