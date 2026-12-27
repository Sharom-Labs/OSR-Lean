module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_01Version4_16.StatedVersion4_16Rule012
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 9.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_01Version4_16Rule012FunctionRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_01Version4_16Rule012FunctionRewriting.conditions rubi09_01Version4_16Rule012FunctionRewriting.body rubi09_01Version4_16Rule012FunctionRewriting.result rubi09_01Version4_16Rule012FunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi09_01Version4_16Rule012FunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a at *
  have H1 := hc
  exact hF

theorem rubi09_01Version4_16Rule012FunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Version4_16Rule012FunctionRewriting.heads rubi09_01Version4_16Rule012FunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Version4_16Rule012FunctionRewriting.heads], fun E _ => rubi09_01Version4_16Rule012FunctionRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi09_01Version4_16Rule012FunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Version4_16Rule012FunctionRewriting.heads rubi09_01Version4_16Rule012FunctionRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Version4_16Rule012FunctionRewriting.heads], fun E _ => rubi09_01Version4_16Rule012FunctionRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
