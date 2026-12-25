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

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `1/3` is no integer. -/
theorem one_third_iff {Q : ℤ → Prop} {p : Prop} :
    ((∃ n : ℤ, (1 * 3⁻¹ : 𝕜) = n ∧ Q n) ∨ p) ↔ p :=
  ⟨of_thirds (.inl rfl), .inr⟩

/-- `2/3` is no integer. -/
theorem two_thirds_iff {Q : ℤ → Prop} {p : Prop} :
    ((∃ n : ℤ, (2 * 3⁻¹ : 𝕜) = n ∧ Q n) ∨ p) ↔ p :=
  ⟨of_thirds (.inr rfl), .inr⟩

/-- `1/3`, written as an inverse, is no integer. -/
theorem third_iff {Q : ℤ → Prop} {p : Prop} :
    ((∃ n : ℤ, (3⁻¹ : 𝕜) = n ∧ Q n) ∨ p) ↔ p := by
  rw [← one_mul (3⁻¹ : 𝕜)]
  exact one_third_iff

/-- `z^(1/3)` is a cube root of `z`, and not `0`. -/
theorem PolyLaws.cube (L : PolyLaws I P) {z : 𝕜} (h : P.powDefined z (1 * 3⁻¹)) :
    P.pow z (1 * 3⁻¹) ^ 3 = z ∧ P.pow z (1 * 3⁻¹) ≠ 0 := by
  have := L.cube_root (c := z) (d := 0) (x := 0) (by simpa using h)
  simp only [zero_mul, add_zero] at this
  exact ⟨this.1, this.2.1⟩

/-- `PolyLaws.cube` with the exponent written as an inverse. -/
theorem PolyLaws.cube_inv (L : PolyLaws I P) {z : 𝕜} (h : P.powDefined z 3⁻¹) :
    P.pow z 3⁻¹ ^ 3 = z ∧ P.pow z 3⁻¹ ≠ 0 := by
  rw [← one_mul (3⁻¹ : 𝕜)] at h ⊢
  exact L.cube h

end OSR.Toolkit
