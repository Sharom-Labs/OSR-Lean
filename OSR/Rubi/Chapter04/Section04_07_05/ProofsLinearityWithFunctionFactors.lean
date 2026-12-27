module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules012To083AndUnreleasedRule072
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Linearity with arbitrary factors and sine or cosine powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Split the sum without imposing an order or nonzero condition on the coefficients. -/
def rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests : CalculusRule := { rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion with
  id := "integration.rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:55"
  conditions := [] }

noncomputable def rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion.heads

theorem rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests.conditions rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests.body rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests.result rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests, rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, List.map_cons, List.map_nil] at hF ⊢
  exact ⟨⟨⟨hF.1, hF.2.1⟩, hF.1, hF.2.2⟩, by ring⟩

theorem rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests.heads rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests.heads, rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion.heads], fun E _ => rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests.heads rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests.heads, rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion.heads], fun E _ => rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Split the sum without imposing an order or nonzero condition on the coefficients. -/
def rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests : CalculusRule := { rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion with
  id := "integration.rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:56"
  conditions := [] }

noncomputable def rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion.heads

theorem rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests.conditions rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests.body rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests.result rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests, rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, List.map_cons, List.map_nil] at hF ⊢
  exact ⟨⟨⟨hF.1, hF.2.1⟩, hF.1, hF.2.2⟩, by ring⟩

theorem rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests.heads rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests.heads, rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion.heads], fun E _ => rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests.heads rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests.heads, rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion.heads], fun E _ => rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansionWithoutSelectionTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
