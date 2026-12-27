module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules018To028
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rewriting affine arguments of arbitrary functions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Align the two affine arguments without restricting the function interpretations or power orders. -/
def rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment : CalculusRule := { rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting with
  id := "integration.rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:25"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment.heads : List HeadSemantics := rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.heads

theorem rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment.conditions rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment.body rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment.result rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment, rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
    linear_combination -hc.1] at hF ⊢
  have hd : env "d" ≠ 0 := by tauto
  have hd₁ : P.powDefined (env "d") (-1) := by
    have := L.pow.int_defined (env "d") (-1) hd
    simpa using this
  have hd₂ : P.pow (env "d") (-1) = (env "d")⁻¹ := by
    have := L.pow.pow_int (env "d") (-1)
    simpa using this
  simp only [hd₂]
  exact ⟨by tauto, by ring1⟩

theorem rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment.heads rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment.heads, rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.heads], fun E _ => rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment.heads rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment.heads, rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.heads], fun E _ => rubi04_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewritingWithAffineAlignment_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


end OSR.Rubi
