module

public import OSR.Toolkit.DefinedCondition
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.BranchCuts

@[expose] public section
noncomputable section

/-! # Half-power shift for a linear base -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- A noninteger input power gives a root on its whole domain. For a constant linear
base the defined coefficient instead supplies the root, even at integer exponents. -/
theorem linear_power_half_shift {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2)
    {c d x n : 𝕜} (hn : (¬∃ k : ℤ, n = k) ∨ d = 0)
    (hc : P.powDefined c (n + 1 * 2⁻¹) ∨ P.powDefined c (n + -1 * 1 * 2⁻¹))
    (hx : P.powDefined (c + d * x) n) :
    I.rootDefined (c + d * x) 2 ∧ I.root (c + d * x) 2 ≠ 0 ∧
      P.powDefined (c + d * x) (n + 1 * 2⁻¹) ∧
      P.pow (c + d * x) (n + 1 * 2⁻¹) = P.pow (c + d * x) n * I.root (c + d * x) 2 := by
  by_cases hi : ∃ k : ℤ, n = k
  · have hd := hn.resolve_left (not_not_intro hi)
    obtain ⟨k, rfl⟩ := hi
    have hr : I.rootDefined c 2 := by
      rcases hc with hp | hp
      · refine H _ _ hp fun ⟨j, hj⟩ => one_half_ne_int (𝕜 := 𝕜) (j - k) ?_
        push_cast
        linear_combination hj
      · refine H _ _ hp fun ⟨j, hj⟩ => one_half_ne_int (𝕜 := 𝕜) (k - j) ?_
        push_cast
        linear_combination -hj
    have hc0 := L.pow.ne_zero _ _ hx
    have hr' : I.rootDefined (c + d * x) 2 := by simpa [hd] using hr
    have hp := L.alg.add _ _ (1 * 2⁻¹) hx (L.root_pow _ _ hr' hc0)
    exact ⟨hr', L.root_ne_zero hr' hc0, hp.1, by rw [hp.2, one_mul, L.pow_half _ hc0]⟩
  · exact L.pow_add_half_eq_mul_sqrt H hx hi

end OSR.Rubi
