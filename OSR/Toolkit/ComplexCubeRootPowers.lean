module

public import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.IntegerLiterals

@[expose] public section

/-!
# Powers with the exponents 1/3 and 2/3 over ℂ

Where these powers are defined, and the small identities that the proofs of the cube-root rules of section 1.1.1.3 share.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A cube root over ℂ is defined exactly off the cut. -/
theorem complexWithHeads_powDefined_third_iff (E : HeadInterpretation ℂ) (z : ℂ) :
    ((PowerExtension.complexWithHeads E).powDefined z (3⁻¹)) ↔ z ∈ Complex.slitPlane := by
  change z ∈ Complex.slitPlane ∨ (z ≠ 0 ∧ ∃ k : ℤ, (3⁻¹ : ℂ) = k) ↔ _
  refine or_iff_left_of_imp fun ⟨_, k, h⟩ => ?_
  exact ((inv_three_int_or_iff (Q := fun _ => True) (p := False)).1 (.inl ⟨k, h, trivial⟩)).elim

/-- The power `2/3` over ℂ is defined exactly off the cut. -/
theorem complexWithHeads_powDefined_two_thirds_iff (E : HeadInterpretation ℂ) (z : ℂ) :
    ((PowerExtension.complexWithHeads E).powDefined z (2 * 3⁻¹)) ↔ z ∈ Complex.slitPlane := by
  change z ∈ Complex.slitPlane ∨ (z ≠ 0 ∧ ∃ k : ℤ, (2 * 3⁻¹ : ℂ) = k) ↔ _
  refine or_iff_left_of_imp fun ⟨_, k, h⟩ => ?_
  exact ((or_iff_of_two_thirds_not_int (Q := fun _ => True) (p := False)).1 (.inl ⟨k, h, trivial⟩)).elim

/-- The square of the complex square root of 3 is 3. -/
theorem complex_sqrt_three_sq : ComplexFunctions.sqrt (3 : ℂ) ^ 2 = 3 := by
  apply InterpretationLaws.complex.root_sq
  exact ⟨intValue_complex_two, Or.inl (by simp)⟩

/-- The complex square root of 3 is not 0. -/
theorem complex_sqrt_three_ne_zero : ComplexFunctions.sqrt (3 : ℂ) ≠ 0 := fun h => by
  have e := complex_sqrt_three_sq
  norm_num [h] at e

/-- The exponent `-1` is an integer; a negative integer exponent only needs its condition `p`. -/
theorem exists_int_eq_neg_one {p : Prop} (h : p) : ∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → p) :=
  ⟨-1, by simp, fun _ => h⟩

/-- The cube of the cube root of a quotient, times the denominator, is the numerator. -/
theorem cube_root_quotient_cubed_mul {N M : ℂ} (h : N * M⁻¹ ∈ Complex.slitPlane) :
    ((N * M⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * M = N := by
  have M0 : M ≠ 0 := fun h0 => Complex.slitPlane_ne_zero h (by rw [h0, inv_zero, mul_zero])
  rw [← Complex.cpow_nat_mul, show (↑(3 : ℕ) * 3⁻¹ : ℂ) = 1 by norm_num, Complex.cpow_one, mul_assoc, inv_mul_cancel₀ M0, mul_one]

/-- The power `2/3` is the square of the cube root. -/
theorem cpow_two_thirds (z : ℂ) : z ^ (2 * 3⁻¹ : ℂ) = (z ^ (3⁻¹ : ℂ)) ^ 2 := Complex.cpow_nat_mul z 2 3⁻¹

/-- The printed argument of the arctangent over one denominator. -/
theorem cube_root_arctangent_argument (s q r z : ℂ) : s⁻¹ + 2 * q * r * (s * z)⁻¹ = (1 + 2 * (q * r * z⁻¹)) * s⁻¹ := by
  rw [mul_inv_rev]; ring

/-- What the functions and powers of a cube-root rule are off the cuts of its logarithm and its arctangent. -/
theorem cube_root_readings_away_from_cuts (E : HeadInterpretation ℂ) :
    (∀ u p : ℂ, (powerAwayFromLogCut E).pow u p = u ^ p) ∧
      (∀ u : ℂ, (complexAwayFromLogCut E).toInt? u = intValue? u) ∧
      (∀ u : ℂ, (complexAwayFromLogCut E).root u 2 = ComplexFunctions.sqrt u) ∧
      (complexAwayFromLogCut E).rootDefined 3 2 ∧
      (∀ u : ℂ, (complexAwayFromLogCut E).arctan u = ComplexFunctions.arctan u) ∧
      (∀ u : ℂ, (complexAwayFromLogCut E).arctanDefined u ↔ 1 + u ^ 2 ∈ Complex.slitPlane) ∧
      (∀ u : ℂ, (complexAwayFromLogCut E).ln u = Complex.log u) ∧
      (∀ u : ℂ, (complexAwayFromLogCut E).lnDefined u ↔ u ∈ Complex.slitPlane) ∧
      (∀ z : ℂ, (powerAwayFromLogCut E).powDefined z (3⁻¹) ↔ z ∈ Complex.slitPlane) ∧
      ∀ z : ℂ, (powerAwayFromLogCut E).powDefined z (2 * 3⁻¹) ↔ z ∈ Complex.slitPlane :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, ⟨intValue_complex_two, .inl (by simp)⟩, fun _ => rfl, fun _ => .rfl,
    fun _ => rfl, fun _ => .rfl, complexWithHeads_powDefined_third_iff E, complexWithHeads_powDefined_two_thirds_iff E⟩

end OSR.Toolkit
