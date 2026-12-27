module

public import OSR.Rubi.Chapter02.Section02_03.ProofsRules078To102
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch

@[expose] public section
noncomputable section

/-! # Exponential identities with their value conditions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed identity without its rule-selection tests. -/
def rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor : CalculusRule := { rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate with
  id := "integration.rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor"
  conditions := [.ne (.pow (.var "F") (.app2 .mul (.var "n") (.var "v"))) (.int 0)] }

theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor.conditions rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor.body rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor.result rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor, rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "F" = F, env "v" = v, env "n" = n at *
  obtain ⟨h3, h4⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  exact ⟨h3, ⟨⟨h1, h2⟩, h3, h4⟩, by field_simp⟩

theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor_holds_real : rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor.HoldsForAllExponents .real := rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor_holds_of_laws InterpretationLaws.real

theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor_holds_off_all_cuts : rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor.HoldsOffAllCuts .complex := rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor_holds_of_laws InterpretationLaws.complex

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor_holds_complex :
    rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>
    rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingWithDefinedDivisor_holds_of_laws (InterpretationLaws.turned_of_pos FieldInterpretation.complex.ext h0 h1)

end OSR.Rubi
