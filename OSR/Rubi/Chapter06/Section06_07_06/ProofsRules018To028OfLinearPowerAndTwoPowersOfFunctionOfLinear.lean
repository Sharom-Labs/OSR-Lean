module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_06.StatedRules018To028
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated.conditions rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated.body rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated.result rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "w0" = w0, env "w1" = w1, env "n" = n,
      env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  exact ⟨⟨H6, H7, H8⟩, H9, H10⟩

theorem rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated.heads rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated.heads], fun E _ => rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated.heads rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated.heads], fun E _ => rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.conditions rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.body rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.result rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨-, -, -, -, hq, -, -, -, hd⟩ := hc
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hF
  have hp := L.pow_eq_of_zpow_eq (e := -1) (r := d⁻¹) (-1) hd (by push_cast; ring) (zpow_neg_one d)
  have ha : b * d⁻¹ * (c + d * x) = a + b * x := by
    field_simp
    linear_combination hq
  rw [hp.2, ha]
  exact ⟨⟨⟨h1, h4, h5⟩, ⟨.inr hp.1, h2⟩, h3⟩, by ring⟩

theorem rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.heads rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.heads], fun E _ => rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.heads rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting.heads], fun E _ => rubi06_07_06Rule028LinearPowerTimesTwoPowersOfFunctionOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
