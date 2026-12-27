module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules018To028
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BracketMoves
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated.heads rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated.heads rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.conditions rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.body rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.result rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  simp only [show env "a" + env "b" * x = env "b" * (env "d")⁻¹ * (env "c" + env "d" * x) by
    have hd : env "d" ≠ 0 := by tauto
    field_simp
    linear_combination -hc.2.2.2.2.1] at hF ⊢
  have hd : env "d" ≠ 0 := by tauto
  have hd₁ : P.powDefined (env "d") (-1) := by
    have := L.pow.int_defined (env "d") (-1) hd
    simpa using this
  have hd₂ : P.pow (env "d") (-1) = (env "d")⁻¹ := by
    have := L.pow.pow_int (env "d") (-1)
    simpa using this
  simp only [hd₂]
  exact ⟨by tauto, by ring1⟩

theorem rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.heads rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.heads], fun E _ => rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.heads rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.heads], fun E _ => rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
