module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_10.StatedRule013
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated.conditions rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated.body rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated.result rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  exact ⟨H5, H6, H7⟩

theorem rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated.heads rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated.heads], fun E _ => rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated.heads rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated.heads], fun E _ => rubi04_05_10Rule013LinearPowerTimesCscPowerUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
