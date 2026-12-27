module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078WithFunctionFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArbitraryFactor
import OSR.Toolkit.ReciprocalPowerFactor
import OSR.Toolkit.WithoutHeads

@[expose] public section

/-! # Pulling a constant out of an integral reciprocal weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private def rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPower : CalculusRule := { rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting with
  conditions := [.int (.var "p"), .ne (.var "d") (.int 0)] }

private theorem rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPower_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPower.conditions rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPower.body rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPower.result rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPower, rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Bool.and_false,
    Bool.false_eq_true, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, IsEmpty.forall_iff, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨⟨k, rfl⟩, hd⟩ := hc
  obtain ⟨⟨hx, h⟩, hA⟩ := hF
  obtain ⟨h1, h2, h3, h4⟩ := InterpretationLaws.pow_add_mul_inv_eq_mul L k hx hd (L.pow.ne_zero _ _ h)
  exact ⟨⟨⟨h1, hd, h2⟩, hA⟩, h3,
    by linear_combination (u * I.exp (n * I.arctan (a * x))) * h4⟩

private theorem rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPower_holds_complex : rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPower.HoldsOffAllCuts .complex := rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPower_holds_of_laws InterpretationLaws.complex

def rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPowerFunctionFactor : CalculusRule := { rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor with
  id := "integration.rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPowerFunctionFactor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m:7"
  conditions := [.int (.var "p"), .ne (.var "d") (.int 0)] }

def rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPowerFunctionFactor.heads : List HeadSemantics := []

theorem rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPowerFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPowerFunctionFactor.heads
    rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPowerFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingWithIntegralReciprocalPower_holds_complex)

end OSR.Rubi
