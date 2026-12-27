module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem Section01_01_03_02.real_pow_add {u p r : ℝ} (hp : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k)
    (hr : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, r = k) :
    (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p + r = k) ∧
    PowerExtension.real.pow u (p + r) = PowerExtension.real.pow u p * PowerExtension.real.pow u r := by
  change _ ∧ u ^ (p + r) = u ^ p * u ^ r
  rcases hp with h | ⟨h, k, rfl⟩
  · exact ⟨Or.inl h, Real.rpow_add h p r⟩
  · rcases hr with h | ⟨h, j, rfl⟩
    · exact ⟨Or.inl h, Real.rpow_add h _ r⟩
    · refine ⟨Or.inr ⟨h, k + j, by push_cast; ring⟩, ?_⟩
      rw [← Int.cast_add, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, zpow_add₀ h]

theorem Section01_01_03_02.real_pow_mul_int {u p : ℝ} (k : ℤ) (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) :
    (0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, p * k = j) ∧
    PowerExtension.real.pow u (p * k) = PowerExtension.real.pow u p ^ k := by
  change _ ∧ u ^ (p * k) = (u ^ p) ^ k
  rcases h with h | ⟨h, j, rfl⟩
  · exact ⟨Or.inl h, by rw [Real.rpow_mul h.le, Real.rpow_intCast]⟩
  · refine ⟨Or.inr ⟨h, j * k, by push_cast; ring⟩, ?_⟩
    rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, zpow_mul]

/-- With an integer exponent the power `x^n` moves out of the binomials. -/
theorem rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting.conditions rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting.body rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting.result rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨k, rfl⟩ := hcs
  obtain ⟨hX, hN, hB⟩ := hF
  have hn : ∀ x : 𝕜, P.powDefined x n → P.powDefined x (-n) ∧ P.pow x (-n) = (P.pow x n)⁻¹ :=
    fun x h => by simpa using A.mul_int x n (-1) h
  have hf : ∀ (u v x : 𝕜) (j : ℤ), P.powDefined x n → P.powDefined (u + v * P.pow x n) (j : 𝕜) →
      P.powDefined (v + u * P.pow x (-n)) (j : 𝕜) ∧ P.pow (u + v * P.pow x n) (j : 𝕜) =
        P.pow x n ^ j * P.pow (v + u * P.pow x (-n)) (j : 𝕜) := fun u v x j h h' => by
    have h0 := A.ne_zero _ _ h
    have e : u + v * P.pow x n = P.pow x n * (v + u * P.pow x (-n)) := by
      rw [(hn x h).2]
      field_simp
      ring
    have h1 := K.ne_zero _ _ h'
    rw [e] at h1
    exact ⟨K.int_defined _ j (right_ne_zero_of_mul h1), by
      rw [e, K.pow_int, K.pow_int, mul_zpow]⟩
  have he : ∀ x : 𝕜, P.powDefined x m → P.powDefined x n → P.powDefined x (m + n * k) ∧
      P.pow x (m + n * k) = P.pow x m * P.pow x n ^ k := fun x h h' => by
    have := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K A 1 k 0 (m + n * k) h h' (by push_cast; ring)
    simpa using this
  refine ⟨⟨(hX.and hN).mono fun x h => (he x h.1 h.2).1, hN.mono fun x h => (hn x h).1,
    (hN.and hB).mono fun x h => (hf a b x k h.1 h.2).1⟩, fun Φ hΦ => hΦ.congr_deriv ?_⟩
  have hx := hX.self_of_nhds
  have h1 := hN.self_of_nhds
  rw [(he t hx h1).2, (hf a b t k h1 hB.self_of_nhds).2]
  ring

theorem rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting_holds_real : rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting_holds_complex : rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule005XPowerTimesBinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi
