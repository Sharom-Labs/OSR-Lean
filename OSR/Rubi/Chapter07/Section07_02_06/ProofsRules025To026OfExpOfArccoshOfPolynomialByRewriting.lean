module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules024To026AndUnreleasedRule026
public import OSR.Toolkit.LinearCombinationFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting.conditions rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting.body rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting.result rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "n" = n at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨h3, h4, h5, h6⟩ := L.exp_arccosh k h2
  have hp := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h5 rfl rfl
  exact ⟨⟨⟨h1, ⟨h1, h3⟩, h1, h4⟩, hp.1⟩, hp.2.trans h6.symm⟩

theorem rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting.heads rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting.heads rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_02_06Rule025ExpOfArccoshOfPolynomialRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting.conditions rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting.body rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting.result rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "n" = n at *
  obtain ⟨-, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h0, h1, h2⟩ := hF
  obtain ⟨h3, h4, h5, h6⟩ := L.exp_arccosh k h2
  have hp := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h5 rfl rfl
  exact ⟨⟨h0, ⟨h1, ⟨h1, h3⟩, h1, h4⟩, hp.1⟩, by rw [hp.2, h6]⟩

theorem rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting.heads rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting.heads rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_02_06Rule026XPowerTimesExpOfArccoshOfPolynomialRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
