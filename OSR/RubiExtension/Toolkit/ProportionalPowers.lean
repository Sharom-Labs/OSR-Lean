module

public import OSR.FractionalPower.Functions
import OSR.RubiExtension.Toolkit.ComplexAffineRootRatios

@[expose] public section

/-! # Combine powers on a proportional base with explicit branch control -/
namespace OSR.RubiExtension.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

/-- The positive-scale alternative must preserve the domain of the rescaled
base even when the exponent is not integral. -/
theorem collect_proportional_powers (A : PowerAlgebraLaws I P) {k u p q : K}
    (h : (∃ j : ℤ, p = j) ∨ I.lt 0 k)
    (hscaled : P.powDefined (k * u) p) (hu : P.powDefined u p) (hq : P.powDefined u q) :
    P.powDefined k p ∧ P.powDefined u (q+p) ∧
      P.pow (k*u) p * P.pow u q = P.pow k p * P.pow u (q+p) := by
  obtain ⟨hk, he⟩ := A.mul_base k u p h hscaled hu
  obtain ⟨hs, ha⟩ := A.add u q p hq hu
  exact ⟨hk, hs, by rw [he,ha]; ring⟩

theorem collect_proportional_powers_real {k u p q : ℝ}
    (h : (∃ j : ℤ, p = j) ∨ FieldInterpretation.real.lt 0 k)
    (hscaled : PowerExtension.real.powDefined (k*u) p) (hq : PowerExtension.real.powDefined u q) :
    PowerExtension.real.powDefined k p ∧ PowerExtension.real.powDefined u (q+p) ∧
      PowerExtension.real.pow (k*u) p * PowerExtension.real.pow u q =
        PowerExtension.real.pow k p * PowerExtension.real.pow u (q+p) := by
  refine collect_proportional_powers PowerAlgebraLaws.real h hscaled ?_ hq
  rcases h with hint | hpos
  · exact Or.inr ⟨PowerDerivativeLaws.real.ne_zero _ _ hq, hint⟩
  · rcases hscaled with hp | ⟨hn, hp⟩
    · exact Or.inl (pos_of_mul_pos_right hp (le_of_lt hpos))
    · exact Or.inr ⟨right_ne_zero_of_mul hn, hp⟩

theorem collect_proportional_powers_complex {k u p q : ℂ}
    (h : (∃ j : ℤ, p = j) ∨ FieldInterpretation.complex.lt 0 k)
    (hscaled : PowerExtension.complex.powDefined (k*u) p) (hq : PowerExtension.complex.powDefined u q) :
    PowerExtension.complex.powDefined k p ∧ PowerExtension.complex.powDefined u (q+p) ∧
      PowerExtension.complex.pow (k*u) p * PowerExtension.complex.pow u q =
        PowerExtension.complex.pow k p * PowerExtension.complex.pow u (q+p) := by
  refine collect_proportional_powers PowerAlgebraLaws.complex h hscaled ?_ hq
  rcases h with hint | hpos
  · exact Or.inr ⟨PowerDerivativeLaws.complex.ne_zero _ _ hq, hint⟩
  · rcases hscaled with hp | ⟨hn, hp⟩
    · have hk : k = (k.re : ℂ) := Complex.ext rfl (by simpa using hpos.2.1)
      rw [hk] at hp
      exact Or.inl ((slit_positive_scale hpos.2.2).1 hp)
    · exact Or.inr ⟨right_ne_zero_of_mul hn, hp⟩

end OSR.RubiExtension.Toolkit
