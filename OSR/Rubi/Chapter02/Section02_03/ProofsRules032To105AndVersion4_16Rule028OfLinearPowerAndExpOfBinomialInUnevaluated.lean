module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules032To105AndVersion4_16Rule028
public import OSR.Toolkit.LinearCombinationFunctions
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluated.heads rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluated.heads rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluated .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["v0", "v1"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluated.heads rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluated.heads rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluated .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["v0", "v1"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting_holds_of_laws [CharZero 𝕜] (L : LogarithmDefinedOffZeroLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting.conditions rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting.body rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting.result rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_one] at hc hF ⊢
  generalize env "F" = F, env "G" = G at *
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hF
  have hF1 := L.ln_defined _ (L.pow.ne_zero _ _ h3)
  have hG1 := L.ln_defined _ (L.pow.ne_zero _ _ h5)
  rw [L.pow_exp _ _ h3 hF1, L.pow_exp _ _ h5 hG1, L.fn.exp_add]
  exact ⟨⟨h1, ⟨h2, hF1⟩, h4, hG1⟩, by ring⟩

theorem rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting.heads rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting.heads], fun E _ => rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting_holds_of_laws (LogarithmDefinedOffZeroLaws.complexWithHeads E)⟩

/-- RUBI 2.3 #104, with F > 0, G > 0. -/
def rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:104"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.fn "v" (.args [(.var "x")])))) (.pow (.var "G") (.fn "w" (.args [(.var "x")]))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .add (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.var "F"))) (.app2 .mul (.fn "w" (.args [(.var "x")])) (.app1 .ln (.var "G")))))))]
  independent := ["F", "G"]
  conditions := [.ne (.var "F") (.int 1),
    .ne (.var "G") (.int 1),
    .gt (.var "F") (.int 0),
    .gt (.var "G") (.int 0)]
  priority := 203412
  description := "RUBI 2.3 #104"
  provenance := migratedListProvenance "rubi:2 Exponentials/2.3 Miscellaneous exponentials:104" "2 Exponentials/2.3 Miscellaneous exponentials.m#104"

/-- The heads `rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.heads : List HeadSemantics := rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting.heads

theorem rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.conditions rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.body rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.result rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "G" = G at *
  obtain ⟨-, -, hF0, hG0⟩ := hc
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hF
  have hF1 := L.ln_of_pos _ hF0
  have hG1 := L.ln_of_pos _ hG0
  rw [L.pow_exp _ _ h3 hF1, L.pow_exp _ _ h5 hG1, L.fn.exp_add]
  exact ⟨⟨h1, ⟨h2, hF1⟩, h4, hG1⟩, by ring⟩


theorem rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.heads rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.heads, rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting.heads],
      fun E _ => rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.heads rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate.heads, rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewriting.heads],
      fun E _ => rubi02_03Rule105FunctionTimesTwoFactorsOfExpOfFunctionRewritingNondegenerate_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
