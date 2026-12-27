module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter02.Section02_03.ProofsRules032To105AndVersion4_16Rule028OfLinearPowerAndExpOfBinomialInUnevaluated

@[expose] public section
noncomputable section

/-! # Exponential identities with their value conditions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed identity without its rule-selection tests. -/
def rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms : CalculusRule := { rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate with
  id := "integration.rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms"
  conditions := [.defined (.app1 .ln (.var "F")), .defined (.app1 .ln (.var "G"))] }

noncomputable def rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms.heads : List HeadSemantics := rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.heads

theorem rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms.conditions rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms.body rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms.result rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms, rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "G" = G at *
  obtain ⟨hF1, hG1⟩ := hc
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hF
  rw [L.pow_exp _ _ h3 hF1, L.pow_exp _ _ h5 hG1, L.fn.exp_add]
  exact ⟨⟨h1, ⟨h2, hF1⟩, h4, hG1⟩, by ring⟩

theorem rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms.heads rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms.heads, rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.heads, rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting.heads],
      fun E _ => rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms.heads rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms.heads, rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.heads, rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting.heads],
      fun E _ => rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithmsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms.withConstantsOffCut with id := "integration.rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithmsWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithmsWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithmsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms.heads

theorem rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithmsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithmsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithmsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms.heads, rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.heads, rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting.heads]) rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingWithDefinedLogarithms_holds_off_all_cuts

end OSR.Rubi
