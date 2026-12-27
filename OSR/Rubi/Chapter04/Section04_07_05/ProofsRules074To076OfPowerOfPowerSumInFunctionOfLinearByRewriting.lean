module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules074To076
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPowerFactor

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.5: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.conditions rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.body rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.result rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hk : ∃ k : ℤ, env "n" = k := by tauto
  have hp : P.powDefined (I.ext.fn "F" [env "c" + env "d" * x]) (env "p") := by tauto
  have hq : P.powDefined (I.ext.fn "F" [env "c" + env "d" * x]) (env "q") := by tauto
  obtain ⟨dq, eq⟩ := L.pow_eq_pow_mul_pow_sub hp hq
  have hv : P.powDefined (env "a" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "p") + env "b" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "q")) (env "n") := by tauto
  obtain ⟨f1, f2, f3⟩ := L.pow_mul_exponent_mul_pow_of_int (w := env "a" + env "b" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "q" + -1 * env "p")) hk hp hv
    (by rw [eq]; ring)
  refine ⟨by tauto, ?_⟩
  linear_combination (I.ext.fn "u" [x]) * f3

theorem rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads], fun E _ =>
    rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads], fun E _ =>
    rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.conditions rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.body rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.result rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hk : ∃ k : ℤ, env "n" = k := by tauto
  have hp : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") := by tauto
  have hq : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") := by tauto
  obtain ⟨dq, eq⟩ := L.pow_eq_pow_mul_pow_sub hp hq
  have hr : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "r") := by tauto
  obtain ⟨dr, er⟩ := L.pow_eq_pow_mul_pow_sub hp hr
  have hv : P.powDefined (env "a" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "r")) (env "n") := by tauto
  obtain ⟨f1, f2, f3⟩ := L.pow_mul_exponent_mul_pow_of_int (w := env "a" + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q" + -1 * env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "r" + -1 * env "p")) hk hp hv
    (by rw [eq, er]; ring)
  refine ⟨by tauto, ?_⟩
  linear_combination (I.ext.fn "u" [x]) * f3

theorem rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads], fun E _ =>
    rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads], fun E _ =>
    rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.conditions rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.body rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.result rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hp : ∃ k : ℤ, env "n" = k := by tauto
  have h1 : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") := by tauto
  have h2 : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") := by tauto
  obtain ⟨d2, e2⟩ := L.pow_eq_pow_mul_pow_sub h1 h2
  obtain ⟨d3, e3⟩ := L.pow_mul_pow_neg h1
  have hv : P.powDefined (env "a" + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q")) (env "n") := by tauto
  obtain ⟨f1, f2, f3⟩ := L.pow_mul_exponent_mul_pow_of_int (w := env "b" + env "a" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (-1 * env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q" + -1 * env "p")) hp h1 hv
    (by rw [e2]; linear_combination -env "a" * e3)
  refine ⟨by tauto, ?_⟩
  linear_combination (I.ext.fn "u" [x]) * f3

theorem rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads], fun E _ =>
    rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.heads], fun E _ =>
    rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
