module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules017To089
public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationSums

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning)
    (hB : I.ext.GivesMeaning Heads.binomial.sym Heads.binomialMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.conditions rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.body rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.result rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨⟨k, hk⟩, hk0, -, -, -, -, hc0, -⟩ := hc
  obtain ⟨⟨hm, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h2
  have hN : ∃ N : ℕ, n = N := by
    have h := L.lt_intCast 1 k (by rwa [Int.cast_one, ← hk])
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k)
    exact ⟨N, by rw [hk, Int.cast_natCast]⟩
  obtain ⟨N, rfl⟩ := hN
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  have h0 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := binomial_even_odd hS (g₀ := binomialSum I N c d x (2 * ·))
    (g₁ := binomialSum I N c d x (2 * · + 1)) (d * x * c⁻¹) N
    (b₀ := N * P.pow 2 (-1)) (b₁ := (N + -1 * 1) * P.pow 2 (-1)) ((N : ℚ) * 2⁻¹)
    (((N : ℚ) + -1 * 1) * 2⁻¹) (by rw [hi]; push_cast; ring) (by rw [hi]; push_cast; ring)
    (by linarith) (by linarith)
    (fun k => binomial_term hB hc0 d x N k (2 * k) (by push_cast; rfl))
    (fun k => binomial_term hB hc0 d x N k (2 * k + 1) (by push_cast; rfl))
  have p1 := L.shift (e := m + 1) 1 1 hm rfl (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (v := c) (e := (N : 𝕜)) N hc0 (by push_cast; rfl) (zpow_natCast c N)
  have p3 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (N : 𝕜)) N h4 (by push_cast; rfl) (zpow_natCast _ N)
  have p4 := L.pow_eq_of_zpow_eq (v := c) (e := -1 * 1) (-1) hc0 (by push_cast; ring) (zpow_neg_one c)
  have e1 : (c + d * x) ^ N = c ^ N * (1 + d * x * c⁻¹) ^ N := by
    rw [← mul_pow]
    congr 1
    field_simp
  refine ⟨⟨⟨⟨hm, p2.1, h0, r0⟩, h3⟩, ⟨p1.1, ⟨p2.1, .inr p4.1⟩, h0, r1⟩, h3⟩, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + d * x * c⁻¹ * T → P.pow x m * (c ^ N * S) * P.pow (a + b * x ^ 2) p +
      P.pow x (m + 1) * (c ^ N * P.pow c (-1 * 1) * d * T) * P.pow (a + b * x ^ 2) p =
      P.pow x m * (c ^ N * Y) * P.pow (a + b * x ^ 2) p := by
    intro S T Y h
    rw [p1.2, zpow_one, zpow_one, p4.2, h]
    ring
  rw [p2.2, p3.2, e1]
  exact key _ _ _ r2

theorem rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads, Heads.finiteSum, Heads.binomial],
      fun E hE => rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.finiteSum (by simp [rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads]) _ rfl) (hE Heads.binomial (by simp [rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads, Heads.finiteSum, Heads.binomial],
      fun E hE => rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.finiteSum (by simp [rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads]) _ rfl) (hE Heads.binomial (by simp [rubi01_01_02_08Rule028XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning)
    (hB : I.ext.GivesMeaning Heads.binomial.sym Heads.binomialMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.conditions rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.body rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.result rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨⟨k, hk⟩, hk0, -, -, he, hc0, -⟩ := hc
  obtain ⟨⟨hm, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h2
  have hN : ∃ N : ℕ, n = N := by
    have h := L.lt_intCast 1 k (by rwa [Int.cast_one, ← hk])
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k)
    exact ⟨N, by rw [hk, Int.cast_natCast]⟩
  obtain ⟨N, rfl⟩ := hN
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  have h0 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := binomial_even_odd hS (g₀ := binomialSum I N c d x (2 * ·))
    (g₁ := binomialSum I N c d x (2 * · + 1)) (d * x * c⁻¹) N
    (b₀ := N * P.pow 2 (-1)) (b₁ := (N + -1 * 1) * P.pow 2 (-1)) ((N : ℚ) * 2⁻¹)
    (((N : ℚ) + -1 * 1) * 2⁻¹) (by rw [hi]; push_cast; ring) (by rw [hi]; push_cast; ring)
    (by linarith) (by linarith)
    (fun k => binomial_term hB hc0 d x N k (2 * k) (by push_cast; rfl))
    (fun k => binomial_term hB hc0 d x N k (2 * k + 1) (by push_cast; rfl))
  have p1 := L.shift (e := m + 1) 1 1 hm rfl (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (v := c) (e := (N : 𝕜)) N hc0 (by push_cast; rfl) (zpow_natCast c N)
  have p3 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (N : 𝕜)) N h4 (by push_cast; rfl) (zpow_natCast _ N)
  have p4 := L.pow_eq_of_zpow_eq (v := c) (e := -1 * 1) (-1) hc0 (by push_cast; ring) (zpow_neg_one c)
  have e1 : (c + d * x) ^ N = c ^ N * (1 + d * x * c⁻¹) ^ N := by
    rw [← mul_pow]
    congr 1
    field_simp
  refine ⟨⟨⟨⟨hm, p2.1, h0, r0⟩, h3⟩, ⟨p1.1, ⟨p2.1, .inr p4.1⟩, h0, r1⟩, h3⟩, he, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + d * x * c⁻¹ * T → P.pow (e * x) m * (c ^ N * S) * P.pow (a + b * x ^ 2) p +
      1 * e⁻¹ * (P.pow (e * x) (m + 1) * (c ^ N * P.pow c (-1 * 1) * d * T) * P.pow (a + b
          * x ^ 2) p) =
      P.pow (e * x) m * (c ^ N * Y) * P.pow (a + b * x ^ 2) p := by
    intro S T Y h
    rw [p1.2, zpow_one, zpow_one, p4.2, h]
    field_simp
  rw [p2.2, p3.2, e1]
  exact key _ _ _ r2

theorem rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads, Heads.finiteSum, Heads.binomial],
      fun E hE => rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.finiteSum (by simp [rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads]) _ rfl) (hE Heads.binomial (by simp [rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads, Heads.finiteSum, Heads.binomial],
      fun E hE => rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.finiteSum (by simp [rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads]) _ rfl) (hE Heads.binomial (by simp [rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)⟩

end

end OSR.Rubi
