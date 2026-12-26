module

public import OSR.Toolkit.BranchCuts
import OSR.Toolkit.VariesQuadratic

@[expose] public section

/-! # Cuts of a scaled monomial plus a constant

A normalizing polynomial can be constant without creating a cut. Only a
constant *on* the cut must be ruled out. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `a + b y` either varies with `y` or is a safe constant. -/
theorem varies_or_off_cut_of_const_add_mul {y : ℂ → ℂ} {t a b : ℂ}
    (hy : HasNonzeroDerivativeNear t y) (h : b ≠ 0 ∨ a ∈ Complex.slitPlane) :
    (HasNonzeroDerivativeNear t fun v => a + b * y v) ∨
      ∀ᶠ v in 𝓝 t, a + b * y v ∈ Complex.slitPlane := by
  by_cases hb : b = 0
  · exact .inr (.of_forall fun _ => by simpa [hb] using h.resolve_left (not_not_intro hb))
  · exact .inl ((hy.const_mul hb).const_add a)

/-- A cut for a normalized monomial `1 + b y` is thin even when `b = 0`. -/
theorem normalized_monomial_varies_or_off_cut {y : ℂ → ℂ} {t b : ℂ}
    (hy : HasNonzeroDerivativeNear t y) :
    (HasNonzeroDerivativeNear t fun v => 1 + b * y v) ∨
      ∀ᶠ v in 𝓝 t, 1 + b * y v ∈ Complex.slitPlane :=
  varies_or_off_cut_of_const_add_mul hy (.inr (by simp))

/-- A normalized quadratic may also degenerate to the safe constant `1`. -/
theorem normalized_quadratic_varies_or_off_cut {y : ℂ → ℂ} {t b c : ℂ}
    (hy : HasNonzeroDerivativeNear t y) (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ y v) :
    (HasNonzeroDerivativeNear t fun v => 1 + (b * y v + c * (y v) ^ 2)) ∨
      ∀ᶠ v in 𝓝 t, 1 + (b * y v + c * (y v) ^ 2) ∈ Complex.slitPlane := by
  by_cases hz : b = 0 ∧ c = 0
  · exact .inr (.of_forall fun _ => by simp [hz.1, hz.2])
  · exact .inl ((hasNonzeroDerivativeNear_quadratic hy hd (by tauto)).const_add 1)

end OSR.Toolkit
