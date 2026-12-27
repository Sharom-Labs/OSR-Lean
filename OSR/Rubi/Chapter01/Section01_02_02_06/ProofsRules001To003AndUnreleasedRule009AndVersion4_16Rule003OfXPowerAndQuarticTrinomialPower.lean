module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_06.StatedRules001To007AndUnreleasedRules007To009AndVersion4_16Rule003
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationSums
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ShiftedPowerProducts
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated.heads rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated.heads rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_06Rule001PolynomialTimesXPowerTimesQuarticTrinomialPowerExpansion .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_06Version4_16Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_02_02_06UnreleasedRule009XPowerTimesPolynomialTimesQuarticTrinomialPowerExpansion.heads]) _ rfl)⟩

open OSR.Toolkit in
private theorem antiderivative_of_x_power_and_even_quartic_coefficients {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.conditions rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.body rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.result := by
  intro env hc t hF
  let L := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  have pow_four (v : 𝕜) : P.pow v 4 = v ^ 4 := by simpa using L.pow_int (u := v) 4
  have toInt_neg_one : I.toInt? (-1 : 𝕜) = some (-1) := by simp
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm, ConditionHoldsWithPowers, Expr.closed, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or, true_or, or_true, toInt?_ofNat, false_implies, Int.reduceNeg, Int.reduceLT, implies_true, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers,
    String.reduceEq, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, ne_eq, not_false_eq_true, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    zpow_neg, zpow_one, zpow_ofNat, pow_one, toInt_ofNat, exists_eq_left', Option.some.injEq, exists_const,
    L.pow.pow_neg_one, L.pow.pow_two, pow_four, toInt_neg_one, Int.reduceNeg, Int.reduceLT, true_implies] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "m" = m at *
  obtain ⟨⟨_, hdegree⟩, ⟨_, h2⟩, ⟨_, h4⟩, hm, ⟨_, hpoly⟩, hd, _, ha, _, _, _⟩ := hc
  let q : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  have hf : Heads.IsPolynomialFunction q := (hP _ _).1 hpoly
  let g : PartialFunction 𝕜 := ⟨fun v => q.val (v ^ 2), fun v => q.dom (v ^ 2)⟩
  have hg : ∀ v, g.dom v ∧ g.val v = q.val (v ^ 2) := fun v => ⟨(hf.choose_spec (v ^ 2)).1, rfl⟩
  obtain ⟨k0, k2, k4, hk0, hk2, hk4, hv⟩ := coefficients_even LP hC hX hf hg (Or.inr hdegree.symm)
  dsimp only [Heads.polynomialCoefficient, g, q] at hk0 hk2 hk4 hv
  simp only [hk0.2, hk2.2, hk4.2] at h2 h4 ⊢
  let u := fun v : 𝕜 => a + b * v ^ 2 + c * v ^ 4
  have du : HasDerivAt u (2 * b * t + 4 * c * t ^ 3) t := by
    unfold u
    convert ((((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a).fun_add
      (((hasDerivAt_id' t).fun_pow 4).const_mul c) using 1
    ring
  have hm1 : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have hDen := mul_ne_zero (mul_ne_zero ha hd) hm1
  have hs : ∃ v, g.dom v := ⟨t, (hg t).1⟩
  refine ⟨hF.mono fun v hv' => ⟨⟨⟨⟨hs, hk0.1⟩, L.pow.defined_add_one hv'.1.1⟩, L.pow.defined_add_one hv'.2⟩, Or.inl hDen⟩, ?_⟩
  have dF := OSR.Toolkit.PowerDerivativeLaws.hasDerivAt_mul_shifted_powers L.pow ((hasDerivAt_id' t).const_mul d) du hF.self_of_nhds.1.1 hF.self_of_nhds.2
  simp only [mul_assoc k0 (P.pow _ (m + 1)) (P.pow _ (p + 1))]
  refine ((dF.const_mul k0).mul_const (a * d * (m + 1))⁻¹).congr_deriv ?_
  rw [hv t]
  let S := (m + 1) * (d * 1) * u t + (p + 1) * (2 * b * t + 4 * c * t ^ 3) * (d * t)
  have he : k0 * S = (k0 + k2 * t ^ 2 + k4 * t ^ 4) * (a * d * (m + 1)) := by
    dsimp only [S, u]
    linear_combination -d * t ^ 2 * h2 - d * t ^ 4 * h4
  generalize P.pow (d * t) m = A, P.pow (u t) p = U
  change k0 * (A * U * S) * (a * d * (m + 1))⁻¹ = A * (k0 + k2 * t ^ 2 + k4 * t ^ 4) * U
  calc
    _ = A * U * (k0 * S) * (a * d * (m + 1))⁻¹ := by ring
    _ = _ := by rw [he]; field_simp

theorem rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm .real :=
  ⟨by simp [rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => antiderivative_of_x_power_and_even_quartic_coefficients (OSR.Toolkit.PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)⟩

theorem rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => antiderivative_of_x_power_and_even_quartic_coefficients (OSR.Toolkit.PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_06Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerClosedForm.heads]) _ rfl)⟩

end

end OSR.Rubi
