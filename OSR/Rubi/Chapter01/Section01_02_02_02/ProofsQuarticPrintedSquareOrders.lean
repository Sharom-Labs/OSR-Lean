module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRule017AndVersion4_16Rule006
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-! # The written scaled square at all integer doubled orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The integer doubled order preserves the written complex power branch. -/
def rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder : CalculusRule := { rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:6"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.heads : List HeadSemantics := rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.heads

theorem rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.conditions rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.body rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.result
      rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp (config := {decide := true}) only [rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder, rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
    Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  have e : c * ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (((b * (2)⁻¹) + (c * (x) ^ 2))) ^ 2 := by
      grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (p := p) (K := K) (by grind) (by grind) (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.heads rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.heads, rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.heads rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.heads, rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
