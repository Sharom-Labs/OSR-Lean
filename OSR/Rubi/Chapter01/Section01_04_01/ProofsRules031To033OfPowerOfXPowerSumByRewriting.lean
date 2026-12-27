module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules031To033
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPowerFactor

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.conditions rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.body rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.result rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hk : ∃ k : ℤ, env "p" = k := by tauto
  have hr : P.powDefined x (env "r") := by tauto
  have hs : P.powDefined x (env "s") := by tauto
  obtain ⟨ds, es⟩ := L.pow_eq_pow_mul_pow_sub hr hs
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s")) (env "p") := by tauto
  obtain ⟨f1, f2, f3⟩ := L.pow_mul_exponent_mul_pow_of_int (w := env "a" + env "b" * P.pow x (env "s" + -1 * env "r")) hk hr hv
    (by rw [es]; ring)
  refine ⟨by tauto, ?_⟩
  linear_combination (I.ext.fn "Fx" [x]) * f3

theorem rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.heads rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.heads], fun E _ =>
    rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.heads rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting.heads], fun E _ =>
    rubi01_04_01Rule031PowerOfXPowerSumTimesFunctionRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.conditions rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.body rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.result rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hk : ∃ k : ℤ, env "p" = k := by tauto
  have hr : P.powDefined x (env "r") := by tauto
  have hs : P.powDefined x (env "s") := by tauto
  obtain ⟨ds, es⟩ := L.pow_eq_pow_mul_pow_sub hr hs
  have ht : P.powDefined x (env "t") := by tauto
  obtain ⟨dt, et⟩ := L.pow_eq_pow_mul_pow_sub hr ht
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t")) (env "p") := by tauto
  obtain ⟨f1, f2, f3⟩ := L.pow_mul_exponent_mul_pow_of_int (w := env "a" + env "b" * P.pow x (env "s" + -1 * env "r") + env "c" * P.pow x (env "t" + -1 * env "r")) hk hr hv
    (by rw [es, et]; ring)
  refine ⟨by tauto, ?_⟩
  linear_combination (I.ext.fn "Fx" [x]) * f3

theorem rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.heads rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.heads], fun E _ =>
    rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.heads rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting.heads], fun E _ =>
    rubi01_04_01Rule032PowerOfXPowerSumTimesFunctionRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.conditions rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.body rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.result rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hk : ∃ k : ℤ, env "p" = k := by tauto
  have hr : P.powDefined x (env "r") := by tauto
  have hs : P.powDefined x (env "s") := by tauto
  obtain ⟨ds, es⟩ := L.pow_eq_pow_mul_pow_sub hr hs
  have ht : P.powDefined x (env "t") := by tauto
  obtain ⟨dt, et⟩ := L.pow_eq_pow_mul_pow_sub hr ht
  have hq : P.powDefined x (env "q") := by tauto
  obtain ⟨dq, eq⟩ := L.pow_eq_pow_mul_pow_sub hr hq
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") + env "c" * P.pow x (env "t") + env "d" * P.pow x (env "q")) (env "p") := by tauto
  obtain ⟨f1, f2, f3⟩ := L.pow_mul_exponent_mul_pow_of_int (w := env "a" + env "b" * P.pow x (env "s" + -1 * env "r") + env "c" * P.pow x (env "t" + -1 * env "r") + env "d" * P.pow x (env "q" + -1 * env "r")) hk hr hv
    (by rw [es, et, eq]; ring)
  refine ⟨by tauto, ?_⟩
  linear_combination (I.ext.fn "Fx" [x]) * f3

theorem rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.heads rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.heads], fun E _ =>
    rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.heads rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting.heads], fun E _ =>
    rubi01_04_01Rule033PowerOfXPowerSumTimesFunctionRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
