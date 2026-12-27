module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules024To026AndUnreleasedRule026
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.InverseHyperbolicExpPowers
import OSR.Toolkit.ExponentialInverseHyperbolic
import OSR.Toolkit.LinearCombinationFunctions

@[expose] public section

/-! # Exponential of a general inverse hyperbolic argument -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Use the principal radical base for arbitrary exponents and arguments. -/
def rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent : CalculusRule :=
  { rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting with
    id := "integration.rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent"
    conditions := []
    description := "Rewrite the exponential as a power of its principal radical base" }

def rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent.heads : List HeadSemantics := []

private theorem rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P)
    (X : ExponentialOfInverseHyperbolicLaws I)
    (hpow : ∀ z n, I.fnDefined .arccosh z →
      P.powDefined (I.exp (I.fn .arccosh z)) n ∧
        P.pow (I.exp (I.fn .arccosh z)) n = I.exp (n * I.fn .arccosh z)) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent.conditions rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent.body rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent.result rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent, rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hF ⊢
  generalize env "n" = n at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨h3, h4, _⟩ := L.root_arccosh _ h2
  obtain ⟨hp, he⟩ := hpow _ n h2
  rw [X.arccosh _ h2] at hp he
  exact ⟨⟨⟨h1, ⟨h1, h3⟩, h1, h4⟩, hp⟩, he⟩

theorem rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent.heads rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent.heads], fun E _ =>
    rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)
      fun z n _ => real_exp_pow_unrestricted (Real.arcosh z) n⟩

theorem rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent.heads rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent.heads], fun E _ =>
    rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewritingForEveryExponent_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)
      exp_arccosh_pow_unrestricted_complex⟩

/-- Use the principal radical base for arbitrary exponents and arguments. -/
def rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent : CalculusRule :=
  { rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting with
    id := "integration.rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent"
    conditions := []
    description := "Rewrite the exponential as a power of its principal radical base" }

def rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent.heads : List HeadSemantics := []

private theorem rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P)
    (X : ExponentialOfInverseHyperbolicLaws I)
    (hpow : ∀ z n, I.fnDefined .arccosh z →
      P.powDefined (I.exp (I.fn .arccosh z)) n ∧
        P.pow (I.exp (I.fn .arccosh z)) n = I.exp (n * I.fn .arccosh z)) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent.conditions rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent.body rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent.result rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent, rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hF ⊢
  generalize env "m" = m, env "n" = n at *
  obtain ⟨h0, h1, h2⟩ := hF
  obtain ⟨h3, h4, _⟩ := L.root_arccosh _ h2
  obtain ⟨hp, he⟩ := hpow _ n h2
  rw [X.arccosh _ h2] at hp he
  exact ⟨⟨h0, ⟨h1, ⟨h1, h3⟩, h1, h4⟩, hp⟩, by rw [he]⟩

theorem rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent.heads rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent.heads], fun E _ =>
    rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)
      fun z n _ => real_exp_pow_unrestricted (Real.arcosh z) n⟩

theorem rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent.heads rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent.heads], fun E _ =>
    rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewritingForEveryExponent_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)
      exp_arccosh_pow_unrestricted_complex⟩

end OSR.Rubi
