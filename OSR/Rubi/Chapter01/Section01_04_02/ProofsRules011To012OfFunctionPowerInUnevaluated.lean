module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_02.StatedRules011To012
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_02Rule011FunctionPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_02Rule011FunctionPowerUnevaluated.conditions rubi01_04_02Rule011FunctionPowerUnevaluated.body rubi01_04_02Rule011FunctionPowerUnevaluated.result rubi01_04_02Rule011FunctionPowerUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_02Rule011FunctionPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "p" = p at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  exact ⟨H2, H3⟩

theorem rubi01_04_02Rule011FunctionPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule011FunctionPowerUnevaluated.heads rubi01_04_02Rule011FunctionPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule011FunctionPowerUnevaluated.heads], fun E _ => rubi01_04_02Rule011FunctionPowerUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_04_02Rule011FunctionPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule011FunctionPowerUnevaluated.heads rubi01_04_02Rule011FunctionPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule011FunctionPowerUnevaluated.heads], fun E _ => rubi01_04_02Rule011FunctionPowerUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated.conditions rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated.body rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated.result rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "p" = p at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  exact ⟨H4, H5, H6⟩

theorem rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated.heads rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated.heads], fun E _ => rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated.heads rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated.heads], fun E _ => rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
