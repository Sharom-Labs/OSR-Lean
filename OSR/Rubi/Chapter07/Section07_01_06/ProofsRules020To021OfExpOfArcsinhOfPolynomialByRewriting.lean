module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules019To021AndUnreleasedRule021
public import OSR.Toolkit.LinearCombinationFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting.conditions rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting.body rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting.result rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "n" = n at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨h3, h4, h5⟩ := L.exp_arcsinh k h2
  have hp := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  exact ⟨⟨⟨h1, h1, h3⟩, hp.1⟩, hp.2.trans h5.symm⟩

theorem rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting.heads rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting.heads rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_01_06Rule020ExpOfArcsinhOfPolynomialRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting.conditions rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting.body rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting.result rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "n" = n at *
  obtain ⟨-, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h0, h1, h2⟩ := hF
  obtain ⟨h3, h4, h5⟩ := L.exp_arcsinh k h2
  have hp := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  exact ⟨⟨h0, ⟨h1, h1, h3⟩, hp.1⟩, by rw [hp.2, h5]⟩

theorem rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting.heads rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting.heads rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi07_01_06Rule021XPowerTimesExpOfArcsinhOfPolynomialRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
