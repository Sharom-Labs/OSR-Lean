module

public import OSR.HeadSemantics

/-!
# The powers `3/4` in a reading rule

Where they are defined over ℝ and over ℂ, and that they are cubes of fourth roots.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

/-- `3/4` is not an integer. -/
theorem three_quarters_ne_int (k : ℤ) : (3 * 4⁻¹ : ℂ) ≠ k := fun h => by
  have h1 : (4 * k : ℂ) = 3 := by rw [← h]; norm_num
  have : 4 * k = 3 := by exact_mod_cast h1
  omega

/-- The power `3/4` over ℂ is defined exactly off the cut. -/
theorem complexWithHeads_powDefined_three_quarters_iff (E : HeadInterpretation ℂ) (z : ℂ) :
    ((PowerExtension.complexWithHeads E).powDefined z (3 * 4⁻¹)) ↔ z ∈ Complex.slitPlane := by
  change z ∈ Complex.slitPlane ∨ (z ≠ 0 ∧ ∃ k : ℤ, (3 * 4⁻¹ : ℂ) = k) ↔ _
  exact or_iff_left_of_imp fun ⟨_, k, h⟩ => (three_quarters_ne_int k h).elim

/-- `3/4` is not an integer. -/
theorem three_quarters_int_or_iff {Q : ℤ → Prop} {p : Prop} : ((∃ n : ℤ, (3 * 4⁻¹ : ℂ) = n ∧ Q n) ∨ p) ↔ p :=
  or_iff_right fun ⟨n, h, _⟩ => three_quarters_ne_int n h

/-- The principal power `3/4` is the cube of the fourth root. -/
theorem complex_cpow_three_quarters (z : ℂ) : z ^ (3 * 4⁻¹ : ℂ) = (z ^ (4⁻¹ : ℂ)) ^ 3 := Complex.cpow_nat_mul z 3 4⁻¹

/-- The power `3/4` over ℝ is defined exactly for positive numbers. -/
theorem real_powDefined_three_quarters_iff (u : ℝ) : PowerExtension.real.powDefined u (3 * 4⁻¹) ↔ 0 < u := by
  change 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, (3 * 4⁻¹ : ℝ) = k) ↔ _
  refine or_iff_left_of_imp fun ⟨_, k, h⟩ => ?_
  have h1 : (4 * k : ℝ) = 3 := by rw [← h]; norm_num
  have : 4 * k = 3 := by exact_mod_cast h1
  omega

/-- `3/4` is not an integer. -/
theorem real_three_quarters_int_or_iff {Q : ℤ → Prop} {p : Prop} : ((∃ n : ℤ, (3 * 4⁻¹ : ℝ) = n ∧ Q n) ∨ p) ↔ p :=
  or_iff_right fun ⟨k, h, _⟩ => by
    have h1 : (4 * k : ℝ) = 3 := by rw [← h]; norm_num
    have : 4 * k = 3 := by exact_mod_cast h1
    omega

end OSR.Toolkit
