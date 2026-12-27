module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.StatedRules005To028
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent : CalculusRule :=
  { rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting with
    id := "integration.rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

noncomputable def rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent.heads : List HeadSemantics := []

theorem rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent.conditions rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent.body rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent.result rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent, rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  subst n2
  obtain ⟨⟨H7, H8⟩, ⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  exact ⟨⟨⟨H7, H8⟩, ⟨⟨H7, H10⟩, H7, H12⟩, H13⟩, rfl⟩


theorem rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent.heads rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent.heads], fun E _ => rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent_holds_of_laws (InterpretationLaws.realWithHeads E)⟩


theorem rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent.heads rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent.heads], fun E _ => rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewritingWithDoubleExponent_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


def rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent : CalculusRule :=
  { rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting with
    id := "integration.rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

noncomputable def rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent.heads : List HeadSemantics := []

theorem rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent.conditions rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent.body rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent.result rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent, rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  subst n2
  obtain ⟨⟨H7, H8⟩, ⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  exact ⟨⟨⟨H7, H8⟩, ⟨⟨H7, H10⟩, H7, H12⟩, H13⟩, rfl⟩


theorem rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent.heads rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent.heads], fun E _ => rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent_holds_of_laws (InterpretationLaws.realWithHeads E)⟩


theorem rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent.heads rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent.heads], fun E _ => rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewritingWithDoubleExponent_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


end OSR.Rubi
