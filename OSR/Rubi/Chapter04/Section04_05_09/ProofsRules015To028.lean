module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.StatedRules005To028
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_05_09Rule027LinearInSecTimesPowerOfQuadraticInSecUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule027LinearInSecTimesPowerOfQuadraticInSecUnevaluated.heads rubi04_05_09Rule027LinearInSecTimesPowerOfQuadraticInSecUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule027LinearInSecTimesPowerOfQuadraticInSecUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_05_09Rule027LinearInSecTimesPowerOfQuadraticInSecUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule027LinearInSecTimesPowerOfQuadraticInSecUnevaluated.heads rubi04_05_09Rule027LinearInSecTimesPowerOfQuadraticInSecUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule027LinearInSecTimesPowerOfQuadraticInSecUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_05_09Rule028LinearInCscTimesPowerOfQuadraticInCscUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule028LinearInCscTimesPowerOfQuadraticInCscUnevaluated.heads rubi04_05_09Rule028LinearInCscTimesPowerOfQuadraticInCscUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule028LinearInCscTimesPowerOfQuadraticInCscUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_05_09Rule028LinearInCscTimesPowerOfQuadraticInCscUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule028LinearInCscTimesPowerOfQuadraticInCscUnevaluated.heads rubi04_05_09Rule028LinearInCscTimesPowerOfQuadraticInCscUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule028LinearInCscTimesPowerOfQuadraticInCscUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting.conditions rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting.body rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting.result rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨rfl, ⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, ⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  exact ⟨⟨⟨H7, H8⟩, ⟨⟨H7, H10⟩, H7, H12⟩, H13⟩, rfl⟩

theorem rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting.heads rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting.heads], fun E _ => rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting.heads rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting.heads], fun E _ => rubi04_05_09Rule015SecPowerTimesPowerOfTrinomialInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting.conditions rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting.body rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting.result rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨rfl, ⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, ⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  exact ⟨⟨⟨H7, H8⟩, ⟨⟨H7, H10⟩, H7, H12⟩, H13⟩, rfl⟩

theorem rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting.heads rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting.heads], fun E _ => rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting.heads rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting.heads], fun E _ => rubi04_05_09Rule016CscPowerTimesPowerOfTrinomialInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
