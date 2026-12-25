module

public import OSR.Rubi.Chapter01.Section01_02_02_05.StatedRules003To008AndUnreleasedRules008To010
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.LinearCombinationSums
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated.heads rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated.heads rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Rule006PolynomialInXSquaredOverQuarticTrinomialUnevaluated.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.conditions rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.body rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.result rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨-, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pn" [v], fun v => I.ext.fnDefined "Pn" [v]⟩
  dsimp only at hN
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.polynomialOfFunction fun v => I.ext.fn "Pn" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pn" [v]] []
        * P.pow 2 (-1)) (b₁ := (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pn" [v]] [] + -1 * 1) * P.pow 2 (-1))
    (N * 2⁻¹) ((N + -1 * 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  refine ⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, h4⟩, ⟨⟨hE, h2⟩, r1⟩, h4⟩, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (a + b * x ^ 2 + c * x ^ 4) p + x * T * P.pow (a + b * x ^ 2 + c
      * x ^ 4) p = Y * P.pow (a + b * x ^ 2 + c * x ^ 4) p := by
    intro S T Y h
    rw [h]
    ring
  exact key _ _ _ r2

theorem rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_05Rule003PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.conditions rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.body rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.result rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨-, h4⟩ := hF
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
        * P.pow 2 (-1)) (b₁ := (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pq" [v]] [] + -1 * 1) * P.pow 2 (-1))
    (N * 2⁻¹) ((N + -1 * 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  refine ⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, h4⟩, ⟨⟨hE, h2⟩, r1⟩, h4⟩, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (a + b * x ^ 2 + c * x ^ 4) p + x * T * P.pow (a + b * x ^ 2 + c
      * x ^ 4) p = Y * P.pow (a + b * x ^ 2 + c * x ^ 4) p := by
    intro S T Y h
    rw [h]
    ring
  exact key _ _ _ r2

theorem rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_05UnreleasedRule010PolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

end

end OSR.Rubi
