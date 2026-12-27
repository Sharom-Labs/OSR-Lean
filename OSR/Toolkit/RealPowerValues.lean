module

public import OSR.FractionalPower.Semantics
import OSR.FractionalPower.RealCounterexample

@[expose] public section
noncomputable section

/-! # Where real powers and roots are defined, and their values. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

theorem real_root_one_and_four : FieldInterpretation.real.root 1 2 = 1 ∧ FieldInterpretation.real.root 4 2 = 2 := by
  refine ⟨Real.sqrt_one, ?_⟩
  change Real.sqrt 4 = 2
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem real_pow_four (u : ℝ) : PowerExtension.real.pow u 4 = u ^ 4 := by
  change u ^ (4 : ℝ) = u ^ 4
  exact_mod_cast Real.rpow_natCast u 4

theorem real_pow_defined_iff (u p : ℝ) :
    PowerExtension.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl

theorem real_lt_iff (u v : ℝ) : FieldInterpretation.real.lt u v ↔ u < v := Iff.rfl

theorem real_root_two_eq (u : ℝ) : FieldInterpretation.real.root u 2 = Real.sqrt u := rfl

theorem real_root_defined_two_iff (u : ℝ) : FieldInterpretation.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [FieldInterpretation.real, intValue?_eq_some_iff]

/-- A nonzero base of the power `-1`. -/
theorem base_ne_zero_of_neg_one_power {u : ℝ} {q : Prop} (hq : q → u ≠ 0)
    (h : q ∨ (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) : u ≠ 0 :=
  h.elim hq fun h => h.elim (fun h => h.ne') fun h => h.1

/-- A power with a half-integer exponent has a positive base. -/
theorem pos_of_half_integer_power {u p : ℝ} (hp : ∃ k : ℤ, FieldInterpretation.real.toInt? (p + 2⁻¹) = some k)
    (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) : 0 < u := by
  rcases h with h | ⟨-, k, hk⟩
  · exact h
  · obtain ⟨j, hj⟩ := hp
    have hj := (FieldInterpretation.real.toInt?_eq _ _).1 hj
    rw [hk] at hj
    have h1 : 2 * k + 1 = 2 * j := by
      have h2 : (2 * k + 1 : ℝ) = 2 * j := by
        have hj' : (k : ℝ) + 2⁻¹ = j := hj
        linarith
      exact_mod_cast h2
    omega

theorem real_pow_add_half {u : ℝ} (p : ℝ) (h : 0 < u) :
    PowerExtension.real.pow u (p + 2⁻¹) = PowerExtension.real.pow u p * √u := by
  change u ^ (p + 2⁻¹) = u ^ p * √u
  rw [Real.rpow_add h, Real.sqrt_eq_rpow, one_div]

theorem real_pow_eq_sqrt_mul_pow_sub_half {u : ℝ} (p : ℝ) (h : 0 < u) :
    PowerExtension.real.pow u p = √u * PowerExtension.real.pow u (p + -2⁻¹) := by
  have e := real_pow_add_half (p + -2⁻¹) h
  rw [neg_add_cancel_right] at e
  rw [e, mul_comm]

theorem real_pow_eq (u p : ℝ) : PowerExtension.real.pow u p = u ^ p := rfl

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem base_ne_zero_of_pow_defined {u p : ℝ} (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) : u ≠ 0 := by
  rcases h with h | h; exacts [h.ne', h.1]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem complex_lt_iff (a b : ℂ) :
    FieldInterpretation.complex.lt a b ↔ a.im = 0 ∧ b.im = 0 ∧ a.re < b.re := Iff.rfl

end

end OSR.Toolkit
