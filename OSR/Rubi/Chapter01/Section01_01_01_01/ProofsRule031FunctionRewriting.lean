module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules031To032
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_01Rule031FunctionRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule031FunctionRewriting.conditions rubi01_01_01_01Rule031FunctionRewriting.body rubi01_01_01_01Rule031FunctionRewriting.result rubi01_01_01_01Rule031FunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_01Rule031FunctionRewriting, AllConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Function.update_self, ite_true, true_and, and_true, Int.reduceNeg, Int.cast_neg,
    Int.cast_one] at hc hF ⊢
  exact hF

theorem rubi01_01_01_01Rule031FunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule031FunctionRewriting.heads rubi01_01_01_01Rule031FunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule031FunctionRewriting.heads], fun E _ => rubi01_01_01_01Rule031FunctionRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_01Rule031FunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule031FunctionRewriting.heads rubi01_01_01_01Rule031FunctionRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule031FunctionRewriting.heads], fun E _ => rubi01_01_01_01Rule031FunctionRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Instance: `a = 1` and `u(x) = x`, giving the constant multiple `I * ∫ x dx`. -/
theorem rubi01_01_01_01Rule032FunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule032FunctionRewriting.heads rubi01_01_01_01Rule032FunctionRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule032FunctionRewriting.heads, Heads.imaginaryUnit], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi01_01_01_01Rule032FunctionRewriting, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Int.cast_zero] at hF ⊢
  exact ⟨hF.2, hF.1, rfl⟩

end

end OSR.Rubi
