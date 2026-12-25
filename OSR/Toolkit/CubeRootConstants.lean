module

public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.CubeRootSubstitution

@[expose] public section

/-!
# Cube roots of constants

`z^(1/3)` and `z^(2/3)` as constants in the coefficients of a rule: where they are defined, and
their relation to `z`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `1/3` is no integer. -/
theorem one_third_int_or_iff {Q : ℤ → Prop} {p : Prop} :
    ((∃ n : ℤ, (1 * 3⁻¹ : 𝕜) = n ∧ Q n) ∨ p) ↔ p :=
  ⟨right_of_thirds_int_or (.inl rfl), .inr⟩

/-- `2/3` is no integer. -/
theorem or_iff_of_two_thirds_not_int {Q : ℤ → Prop} {p : Prop} :
    ((∃ n : ℤ, (2 * 3⁻¹ : 𝕜) = n ∧ Q n) ∨ p) ↔ p :=
  ⟨right_of_thirds_int_or (.inr rfl), .inr⟩

/-- `1/3`, written as an inverse, is no integer. -/
theorem inv_three_int_or_iff {Q : ℤ → Prop} {p : Prop} :
    ((∃ n : ℤ, (3⁻¹ : 𝕜) = n ∧ Q n) ∨ p) ↔ p := by
  rw [← one_mul (3⁻¹ : 𝕜)]
  exact one_third_int_or_iff

/-- `z^(1/3)` is a cube root of `z`, and not `0`. -/
theorem PolynomialLawsNearPoint.pow_one_third_cubed_and_ne_zero (L : PolynomialLawsNearPoint I P) {z : 𝕜} (h : P.powDefined z (1 * 3⁻¹)) :
    P.pow z (1 * 3⁻¹) ^ 3 = z ∧ P.pow z (1 * 3⁻¹) ≠ 0 := by
  have := L.hasDerivAt_cube_root_linear (c := z) (d := 0) (x := 0) (by simpa using h)
  simp only [zero_mul, add_zero] at this
  exact ⟨this.1, this.2.1⟩

/-- `PolynomialLawsNearPoint.pow_one_third_cubed_and_ne_zero` with the exponent written as an inverse. -/
theorem PolynomialLawsNearPoint.pow_inv_three_cubed_and_ne_zero (L : PolynomialLawsNearPoint I P) {z : 𝕜} (h : P.powDefined z 3⁻¹) :
    P.pow z 3⁻¹ ^ 3 = z ∧ P.pow z 3⁻¹ ≠ 0 := by
  rw [← one_mul (3⁻¹ : 𝕜)] at h ⊢
  exact L.pow_one_third_cubed_and_ne_zero h

end OSR.Toolkit
