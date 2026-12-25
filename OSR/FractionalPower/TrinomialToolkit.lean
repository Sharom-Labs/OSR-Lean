module

public import OSR.FractionalPower.Toolkit

@[expose] public section

/-! # Powers of one base under `fractional_powers/1`

Facts shared by the sections on trinomials in `x^n`. -/

namespace OSR.FractionalPower

open OSR OSR.Calculus

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The powers of `x^n` that occur in the rules, from one defined power. -/
theorem double_and_negative_power_values {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    {x n : 𝕜} (h : P.powDefined x n) :
    P.pow x n ≠ 0 ∧ P.powDefined x (2 * n) ∧ P.pow x (2 * n) = P.pow x n ^ 2 ∧
      P.pow x (-n) = (P.pow x n)⁻¹ ∧ P.pow x (-(2 * n)) = (P.pow x n ^ 2)⁻¹ := by
  have zero : P.pow x 0 = 1 := by simpa using K.pow_int x 0
  have h1 := (combine x n n (-1) h h).2
  have h2 := combine x n n 1 h h
  have h3 := (combine x n n (-2) h h).2
  have h4 := (combine x n n (-3) h h).2
  push_cast at h1 h2 h3 h4
  rw [show n + n * -1 = 0 by ring, zero] at h1
  rw [show n + n * 1 = 2 * n by ring] at h2
  rw [show n + n * -2 = -n by ring] at h3
  rw [show n + n * -3 = -(2 * n) by ring] at h4
  have h0 : P.pow x n ≠ 0 := left_ne_zero_of_mul (h1 ▸ one_ne_zero)
  refine ⟨h0, h2.1, by rw [h2.2, zpow_one, sq], ?_, ?_⟩
  · rw [h3, zpow_neg, zpow_ofNat]; field_simp
  · rw [h4, zpow_neg, zpow_ofNat]; field_simp

/-- Sums and integer multiples of defined real exponents. -/
theorem real_defined_and_pow_add_mul_int (u m n : ℝ) (k : ℤ) (hm : PowerExtension.real.powDefined u m)
    (hn : PowerExtension.real.powDefined u n) : PowerExtension.real.powDefined u (m + n * k) ∧
    PowerExtension.real.pow u (m + n * k) = PowerExtension.real.pow u m * PowerExtension.real.pow u n ^ k := by
  by_cases hu : 0 < u
  · exact ⟨Or.inl hu, (Real.rpow_add hu _ _).trans (by rw [Real.rpow_mul_intCast hu.le]; rfl)⟩
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  refine ⟨Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩, ?_⟩
  rw [← Int.cast_mul, ← Int.cast_add]
  simp only [PowerDerivativeLaws.real.pow_int]
  rw [zpow_add₀ h0, zpow_mul]

/-- Sums and integer multiples of defined complex exponents. -/
theorem complex_defined_and_pow_add_mul_int (u m n : ℂ) (k : ℤ) (hm : PowerExtension.complex.powDefined u m)
    (hn : PowerExtension.complex.powDefined u n) : PowerExtension.complex.powDefined u (m + n * k) ∧
    PowerExtension.complex.pow u (m + n * k) =
      PowerExtension.complex.pow u m * PowerExtension.complex.pow u n ^ k := by
  refine ⟨?_, (Complex.cpow_add _ _ (PowerDerivativeLaws.complex.ne_zero _ _ hm)).trans
    (by rw [mul_comm n, Complex.cpow_int_mul]; rfl)⟩
  by_cases hu : u ∈ Complex.slitPlane
  · exact Or.inl hu
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  exact Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩

end OSR.FractionalPower
