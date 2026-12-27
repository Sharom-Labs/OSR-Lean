module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules055To062
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting.conditions rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting.body rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting.result rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1⟩ := hc
  obtain ⟨⟨H2, H3, H4⟩, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.fn .arcsin (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arcsin (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H5, hp1.1⟩, H2, H3, H4⟩, ?_⟩
  ring

theorem rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting.heads rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting.heads rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting.conditions rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting.body rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting.result rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1⟩ := hc
  obtain ⟨⟨H2, H3, H4⟩, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.fn .arccos (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arccos (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H5, hp1.1⟩, H2, H3, H4⟩, ?_⟩
  ring

theorem rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting.heads rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting.heads rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated.conditions rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated.body rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated.result rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, H7, H8⟩ := hF
  exact ⟨⟨H4, H5, H6⟩, H7, H8⟩

theorem rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated.heads rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated.heads rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated.conditions rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated.body rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated.result rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, H7, H8⟩ := hF
  exact ⟨⟨H4, H5, H6⟩, H7, H8⟩

theorem rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated.heads rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated.heads rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting.conditions rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting.body rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting.result rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H5, H6, H7⟩, H8⟩, H9, H10⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination -(d * (c
      * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination -(d * (c
      * x - 1)) * h)
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ k2 = (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c * x + 1) ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .arcsin (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arcsin (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, H9, hp2.1⟩, H5, H6, H7⟩, ?_⟩
  ring

theorem rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting.heads rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting.heads rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting.conditions rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting.body rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting.result rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H5, H6, H7⟩, H8⟩, H9, H10⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination -(d * (c
      * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination -(d * (c
      * x - 1)) * h)
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ k2 = (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c * x + 1) ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .arccos (c * x)) (e := (k1 : 𝕜)) (r := I.fn .arccos (c
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, H9, hp2.1⟩, H5, H6, H7⟩, ?_⟩
  ring

theorem rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting.heads rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting.heads rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting.conditions rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting.body rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting.result rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H10 (by push_cast; ring)
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -(d * (c
      * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -(d * (c
      * x - 1)) * h)
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ k2 = (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c * x + 1) ^ k2)) k2 H10
      (by ring) (by rw [hb1])
  have hn3 : a + I.fn .arcsin (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsin (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arcsin (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, ⟨H7, H8, H9⟩, H11, hp2.1⟩, ?_⟩
  ring

theorem rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting.heads rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting.heads rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting.conditions rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting.body rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting.result rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, ⟨k2, hi1⟩, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H10 (by push_cast; ring)
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -(d * (c
      * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -(d * (c
      * x - 1)) * h)
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ k2 = (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c * x + 1) ^ k2)) k2 H10
      (by ring) (by rw [hb1])
  have hn3 : a + I.fn .arccos (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccos (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arccos (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, ⟨H7, H8, H9⟩, H11, hp2.1⟩, ?_⟩
  ring

theorem rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting.heads rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting.heads rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
