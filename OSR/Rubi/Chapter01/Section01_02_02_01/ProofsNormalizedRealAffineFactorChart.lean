module

public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules011To012ByRewriting
import OSR.Toolkit.Algebraic
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Splitting the normalized real factors at their actual signs -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem real_split_normalized_factors (u s r p q : ℝ)
    (hs : (∃ j : ℤ, p = j) ∨ (¬ ∃ j : ℤ, q = j) ∨ (0 ≤ s ∧ r ≤ 0))
    (hu : PowerExtension.real.powDefined u q)
    (hQ : PowerExtension.real.powDefined (u * (s + r * u)) p) :
    PowerExtension.real.powDefined u (p + q) ∧
    PowerExtension.real.powDefined (s + r * u) p ∧
    PowerExtension.real.pow u (p + q) * PowerExtension.real.pow (s + r * u) p =
      PowerExtension.real.pow u q * PowerExtension.real.pow (u * (s + r * u)) p := by
  have K := PowerDerivativeLaws.real
  have h0 := K.ne_zero _ _ hQ
  by_cases h : ∃ j : ℤ, p = j
  · obtain ⟨j, rfl⟩ := h
    have ⟨e, a⟩ := Toolkit.real_pow_add_mul_intCast u q (j : ℝ) 1 hu (K.int_defined _ _ (left_ne_zero_of_mul h0))
    simp only [Int.cast_one, mul_one, zpow_one] at a e
    rw [add_comm q] at a e
    refine ⟨e, K.int_defined _ _ (right_ne_zero_of_mul h0), ?_⟩
    rw [a, K.pow_int, K.pow_int, K.pow_int, mul_zpow]
    ring
  · have hpos := hQ.resolve_right fun h' => h h'.2
    have hu' : 0 < u := by
      rcases hs.resolve_left h with h' | ⟨hs, hr⟩
      · exact hu.resolve_right fun hz => h' hz.2
      · by_contra hn
        have hu0 := le_of_not_gt hn
        have hv0 := add_nonneg hs (mul_nonneg_of_nonpos_of_nonpos hr hu0)
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hu0 hv0)) hpos
    have hv' := pos_of_mul_pos_right hpos hu'.le
    refine ⟨.inl hu', .inl hv', ?_⟩
    change u ^ (p + q) * (s + r * u) ^ p = u ^ q * (u * (s + r * u)) ^ p
    rw [Real.rpow_add hu', Real.mul_rpow hu'.le hv'.le]
    ring

/-- The affine factor's nonnegative intercept and nonpositive slope exclude two negative factors. -/
def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnRealFactorDomain : CalculusRule := { rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnRealFactorDomain"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:10"
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)),
    .or (.int (.var "p")) (.or (.nint (.var "q")) (.ge (.int 0) (.var "c"))),
    .or (.int (.var "p")) (.or (.nint (.var "q")) (.ge (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "d") (.int 2))))) (.int 0))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

/-- The affine factor's nonnegative intercept and nonpositive slope exclude two negative factors. -/
def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerateOnRealFactorDomain : CalculusRule := { rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate with
  id := "integration.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerateOnRealFactorDomain"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:10"
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)),
    .or (.int (.var "p")) (.or (.nint (.var "q")) (.ge (.int 0) (.var "c"))),
    .or (.int (.var "p")) (.or (.nint (.var "q")) (.ge (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "d") (.int 2))))) (.int 0))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnRealFactorDomain_holds_real : rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnRealFactorDomain.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnRealFactorDomain.conditions rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnRealFactorDomain.body rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnRealFactorDomain.result rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnRealFactorDomain.integrals
  intro env hcs t hF
  simp [ rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnRealFactorDomain, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "u" = u, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [FieldInterpretation.toInt?_eq, Toolkit.real_lt_iff] at hcs
  obtain ⟨rfl, hrel, hc, hs, hd, he⟩ := hcs
  obtain ⟨⟨hN, hU⟩, -, hQ⟩ := hF
  let s := a * d⁻¹ - c * (e ^ 2)⁻¹ * d
  let r := c * (e ^ 2)⁻¹
  have hchart : (∃ j : ℤ, p = j) ∨ (¬ ∃ j : ℤ, q = j) ∨ (0 ≤ s ∧ r ≤ 0) := by
    by_cases hp : ∃ j : ℤ, p = j
    · exact .inl hp
    by_cases hq : ∃ j : ℤ, q = j
    · have hn : ¬ (∀ i : ℤ, ¬ q = i) := fun h => by obtain ⟨i, hi⟩ := hq; exact h i hi
      have hc' : c ≤ 0 := by
        rcases (hc.resolve_left hp).resolve_left hn with h | h <;> linarith
      have hs' : 0 ≤ d * (a * e ^ 2 + -1 * c * d ^ 2) := by
        rcases (hs.resolve_left hp).resolve_left hn with h | h | h
        · simpa only [neg_mul, one_mul] using h.le
        · simp [h]
        · rw [show a * e ^ 2 + -1 * c * d ^ 2 = 0 by linarith]
          simp
      have hS : s * (d ^ 2 * e ^ 2) = d * (a * e ^ 2 + -1 * c * d ^ 2) := by
        dsimp [s]
        field_simp <;> ring
      refine .inr (.inr ⟨?_, mul_nonpos_of_nonpos_of_nonneg hc' (by positivity)⟩)
      exact nonneg_of_mul_nonneg_left (hS ▸ hs') (by positivity)
    · exact .inr (.inl hq)
  let U (x : ℝ) := d + e * PowerExtension.real.pow x n
  have V (x : ℝ) : a * d⁻¹ + c * e⁻¹ * PowerExtension.real.pow x n = s + r * U x := by
    dsimp [s, r, U]
    field_simp <;> ring
  have Q (x : ℝ) (hx : PowerExtension.real.powDefined x n) :
      a + b * PowerExtension.real.pow x n + c * PowerExtension.real.pow x (2 * n) =
        U x * (s + r * U x) := by
    rw [(Toolkit.pow_two_mul_eq_sq Toolkit.real_pow_add_mul_intCast hx).2, ← V]
    dsimp [U]
    field_simp
    linear_combination -PowerExtension.real.pow x n * hrel
  have hLocal := ((hN.and hU).and hQ).mono fun x hx =>
    real_split_normalized_factors (U x) s r p q hchart hx.1.2 (Q x hx.1.1 ▸ hx.2)
  refine ⟨⟨⟨hN, hLocal.mono fun x hx => hx.1⟩, ⟨Or.inl hd, Or.inl he, hN⟩, ?_⟩, fun F hF => ?_⟩
  · exact hLocal.mono fun x hx => (V x).symm ▸ hx.2.1
  convert hF using 1
  symm
  change u * PowerExtension.real.pow (U t) (p + q) *
      PowerExtension.real.pow (a * d⁻¹ + c * e⁻¹ * PowerExtension.real.pow t n) p = _
  rw [V, mul_assoc, hLocal.self_of_nhds.2.2, ← Q t hN.self_of_nhds, ← mul_assoc]

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerateOnRealFactorDomain_holds_real : rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerateOnRealFactorDomain.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingOnRealFactorDomain_holds_real

/-- The affine factor's nonnegative intercept and nonpositive slope exclude two negative factors. -/
def rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingOnRealFactorDomain : CalculusRule := { rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingOnRealFactorDomain"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:11"
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)),
    .or (.int (.var "p")) (.or (.nint (.var "q")) (.ge (.int 0) (.var "c"))),
    .or (.int (.var "p")) (.or (.nint (.var "q")) (.ge (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "d") (.int 2))))) (.int 0))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

/-- The affine factor's nonnegative intercept and nonpositive slope exclude two negative factors. -/
def rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerateOnRealFactorDomain : CalculusRule := { rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate with
  id := "integration.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerateOnRealFactorDomain"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:11"
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)),
    .or (.int (.var "p")) (.or (.nint (.var "q")) (.ge (.int 0) (.var "c"))),
    .or (.int (.var "p")) (.or (.nint (.var "q")) (.ge (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "d") (.int 2))))) (.int 0))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingOnRealFactorDomain_holds_real : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingOnRealFactorDomain.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingOnRealFactorDomain.conditions rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingOnRealFactorDomain.body rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingOnRealFactorDomain.result rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingOnRealFactorDomain.integrals
  intro env hcs t hF
  simp [ rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingOnRealFactorDomain, rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "u" = u, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [FieldInterpretation.toInt?_eq, Toolkit.real_lt_iff] at hcs
  obtain ⟨rfl, hrel, hc, hs, hd, he⟩ := hcs
  obtain ⟨⟨hN, hU⟩, -, hQ⟩ := hF
  let s := a * d⁻¹ - c * (e ^ 2)⁻¹ * d
  let r := c * (e ^ 2)⁻¹
  have hchart : (∃ j : ℤ, p = j) ∨ (¬ ∃ j : ℤ, q = j) ∨ (0 ≤ s ∧ r ≤ 0) := by
    by_cases hp : ∃ j : ℤ, p = j
    · exact .inl hp
    by_cases hq : ∃ j : ℤ, q = j
    · have hn : ¬ (∀ i : ℤ, ¬ q = i) := fun h => by obtain ⟨i, hi⟩ := hq; exact h i hi
      have hc' : c ≤ 0 := by
        rcases (hc.resolve_left hp).resolve_left hn with h | h <;> linarith
      have hs' : 0 ≤ d * (a * e ^ 2 + -1 * c * d ^ 2) := by
        rcases (hs.resolve_left hp).resolve_left hn with h | h | h
        · simpa only [neg_mul, one_mul] using h.le
        · simp [h]
        · rw [show a * e ^ 2 + -1 * c * d ^ 2 = 0 by linarith]
          simp
      have hS : s * (d ^ 2 * e ^ 2) = d * (a * e ^ 2 + -1 * c * d ^ 2) := by
        dsimp [s]
        field_simp <;> ring
      refine .inr (.inr ⟨?_, mul_nonpos_of_nonpos_of_nonneg hc' (by positivity)⟩)
      exact nonneg_of_mul_nonneg_left (hS ▸ hs') (by positivity)
    · exact .inr (.inl hq)
  let U (x : ℝ) := d + e * PowerExtension.real.pow x n
  have V (x : ℝ) : a * d⁻¹ + c * e⁻¹ * PowerExtension.real.pow x n = s + r * U x := by
    dsimp [s, r, U]
    field_simp <;> ring
  have Q (x : ℝ) (hx : PowerExtension.real.powDefined x n) :
      a + c * PowerExtension.real.pow x (2 * n) =
        U x * (s + r * U x) := by
    rw [(Toolkit.pow_two_mul_eq_sq Toolkit.real_pow_add_mul_intCast hx).2, ← V]
    dsimp [U]
    field_simp
    linear_combination -PowerExtension.real.pow x n * hrel
  have hLocal := ((hN.and hU).and hQ).mono fun x hx =>
    real_split_normalized_factors (U x) s r p q hchart hx.1.2 (Q x hx.1.1 ▸ hx.2)
  refine ⟨⟨⟨hN, hLocal.mono fun x hx => hx.1⟩, ⟨Or.inl hd, Or.inl he, hN⟩, ?_⟩, fun F hF => ?_⟩
  · exact hLocal.mono fun x hx => (V x).symm ▸ hx.2.1
  convert hF using 1
  symm
  change u * PowerExtension.real.pow (U t) (p + q) *
      PowerExtension.real.pow (a * d⁻¹ + c * e⁻¹ * PowerExtension.real.pow t n) p = _
  rw [V, mul_assoc, hLocal.self_of_nhds.2.2, ← Q t hN.self_of_nhds, ← mul_assoc]

theorem rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerateOnRealFactorDomain_holds_real : rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerateOnRealFactorDomain.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingOnRealFactorDomain_holds_real

end OSR.Rubi
