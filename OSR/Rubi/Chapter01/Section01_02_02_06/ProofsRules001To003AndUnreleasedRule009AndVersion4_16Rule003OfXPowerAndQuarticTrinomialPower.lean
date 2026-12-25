module

public import OSR.Rubi.Chapter01.Section01_02_02_06.StatedRules001To007AndUnreleasedRules007To009AndVersion4_16Rule003
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.LinearCombinationSums
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated.heads rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated.heads rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.conditions rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.body rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.result rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, hd, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨-, hm⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  dsimp only at hN
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.polynomialOfFunction fun v => I.ext.fn "Pq" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pq" [v]] []
        * P.pow 2 (-1) + 1) (b₁ := (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pq" [v]] [] + 1) * P.pow 2 (-1))
    (N * 2⁻¹ + 1) ((N + 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  have p1 := L.shift (e := m + 1) 1 1 hm rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, hm⟩, h4⟩, ⟨⟨⟨hE, h2⟩, r1⟩, p1.1⟩, h4⟩, hd, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (d * x) m * P.pow (a + b * x ^ 2 + c * x ^ 4) p +
      1 * d⁻¹ * (T * P.pow (d * x) (m + 1) * P.pow (a + b * x ^ 2 + c * x ^ 4) p) = Y * P.pow (d
          * x) m * P.pow (a + b * x ^ 2 + c * x ^ 4) p := by
    intro S T Y h
    rw [h, p1.2, zpow_one, zpow_one]
    generalize P.pow (d * x) m = X
    field_simp
  exact key _ _ _ r2

theorem rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨-, -, hd, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h1
  have hx := right_ne_zero_of_mul h4
  have p1 := L.shift (e := m + 2) 1 2 h1 rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨p1.1, h2, pow_ne_zero 2 hx⟩, h3⟩, pow_ne_zero 2 hd, ?_⟩
  rw [p1.2, zpow_one]
  generalize P.pow (d * x) m = X
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = Y
  norm_cast
  field_simp

theorem rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient],
      fun E _ => rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient],
      fun E _ => rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.conditions rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.body rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.result rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, hd, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨hm, -⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  dsimp only at hN
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.polynomialOfFunction fun v => I.ext.fn "Pq" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pq" [v]] []
        * P.pow 2 (-1) + 1) (b₁ := (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pq" [v]] [] + -1 * 1) * P.pow 2 (-1) + 1)
    (N * 2⁻¹ + 1) ((N + -1 * 1) * 2⁻¹ + 1) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  have p1 := L.shift (e := m + 1) 1 1 hm rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨⟨hm, ⟨⟨hE, h2⟩, r0⟩⟩, h4⟩, ⟨p1.1, ⟨⟨hE, h2⟩, r1⟩⟩, h4⟩, hd, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → P.pow (d * x) m * S * P.pow (a + b * x ^ 2 + c * x ^ 4) p +
      1 * d⁻¹ * (P.pow (d * x) (m + 1) * T * P.pow (a + b * x ^ 2 + c * x ^ 4) p) = P.pow (d
          * x) m * Y * P.pow (a + b * x ^ 2 + c * x ^ 4) p := by
    intro S T Y h
    rw [h, p1.2, zpow_one, zpow_one]
    generalize P.pow (d * x) m = X
    field_simp
  exact key _ _ _ r2

theorem rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

end

end OSR.Rubi
