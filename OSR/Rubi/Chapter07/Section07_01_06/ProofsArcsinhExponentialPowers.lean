module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules019To021AndUnreleasedRule021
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
def rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent : CalculusRule :=
  { rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting with
    id := "integration.rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent"
    conditions := []
    description := "Rewrite the exponential as a power of its principal radical base" }

def rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent.heads : List HeadSemantics := []

private theorem rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P)
    (X : ExponentialOfInverseHyperbolicLaws I)
    (hpow : ∀ z n, I.fnDefined .arcsinh z →
      P.powDefined (I.exp (I.fn .arcsinh z)) n ∧
        P.pow (I.exp (I.fn .arcsinh z)) n = I.exp (n * I.fn .arcsinh z)) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent.conditions rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent.body rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent.result rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent, rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hF ⊢
  generalize env "n" = n at *
  obtain ⟨h1, h2⟩ := hF
  have h3 := (L.inverse.arcsinh_root _ h2).1
  obtain ⟨hp, he⟩ := hpow _ n h2
  rw [X.arcsinh _ h2] at hp he
  exact ⟨⟨⟨h1, h1, h3⟩, hp⟩, he⟩

theorem rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent.heads rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent.heads], fun E _ =>
    rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)
      fun z n _ => real_exp_pow_unrestricted (Real.arsinh z) n⟩

theorem rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent.heads rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent.heads], fun E _ =>
    rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewritingForEveryExponent_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)
      exp_arcsinh_pow_unrestricted_complex⟩

/-- Use the principal radical base for arbitrary exponents and arguments. -/
def rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent : CalculusRule :=
  { rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting with
    id := "integration.rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent"
    conditions := []
    description := "Rewrite the exponential as a power of its principal radical base" }

def rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent.heads : List HeadSemantics := []

private theorem rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P)
    (X : ExponentialOfInverseHyperbolicLaws I)
    (hpow : ∀ z n, I.fnDefined .arcsinh z →
      P.powDefined (I.exp (I.fn .arcsinh z)) n ∧
        P.pow (I.exp (I.fn .arcsinh z)) n = I.exp (n * I.fn .arcsinh z)) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent.conditions rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent.body rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent.result rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent, rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hF ⊢
  generalize env "m" = m, env "n" = n at *
  obtain ⟨h0, h1, h2⟩ := hF
  have h3 := (L.inverse.arcsinh_root _ h2).1
  obtain ⟨hp, he⟩ := hpow _ n h2
  rw [X.arcsinh _ h2] at hp he
  exact ⟨⟨h0, ⟨h1, h1, h3⟩, hp⟩, by rw [he]⟩

theorem rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent.heads rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent.heads], fun E _ =>
    rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)
      fun z n _ => real_exp_pow_unrestricted (Real.arsinh z) n⟩

theorem rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent.heads rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent.heads], fun E _ =>
    rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewritingForEveryExponent_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)
      exp_arcsinh_pow_unrestricted_complex⟩

end OSR.Rubi
