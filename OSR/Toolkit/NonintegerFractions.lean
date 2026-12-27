module

public import OSR.Interp
import OSR.FractionalPower.Semantics

@[expose] public section
noncomputable section

/-! # Fractions that are not integers. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem not_exists_toInt_two_thirds [CharZero 𝕜] (I : FieldInterpretation 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (2 * 3⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((2 : ℤ) : 𝕜) = ((3 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem not_exists_toInt_three_quarters [CharZero 𝕜] (I : FieldInterpretation 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (3 * 4⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((3 : ℤ) : 𝕜) = ((4 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem not_exists_toInt_one_third [CharZero 𝕜] (I : FieldInterpretation 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (3⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((1 : ℤ) : 𝕜) = ((3 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem not_exists_toInt_one_quarter [CharZero 𝕜] (I : FieldInterpretation 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (4⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((1 : ℤ) : 𝕜) = ((4 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem not_exists_toInt_five_quarters [CharZero 𝕜] (I : FieldInterpretation 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (5 * 4⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((5 : ℤ) : 𝕜) = ((4 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem not_exists_toInt_one_sixth [CharZero 𝕜] (I : FieldInterpretation 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (6⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((1 : ℤ) : 𝕜) = ((6 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem not_exists_toInt_seven_sixths [CharZero 𝕜] (I : FieldInterpretation 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (7 * 6⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((7 : ℤ) : 𝕜) = ((6 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

end

end OSR.Toolkit
