module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules018To028WithPowersOfCoshOrSinhOfLinearInLogOfX
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Split the hyperbolic factor while keeping the logarithmic weight -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Use the two exponentials of the original argument, without opening either logarithm. -/
def rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms : CalculusRule := { rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion with
  id := "integration.rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m:27"
  conditions := []
  result := .app2 .mul (.pow (.int 2) (.int (-1))) (.app2 .sub (.var "I1") (.var "I2"))
  integrals := [("I1", .app2 .mul powerQOfHTimesLogarithmTerm (.app1 .exp dTimesAPlusBTimesLogarithm)),
    ("I2", .app2 .mul powerQOfHTimesLogarithmTerm (.app1 .exp (.app1 .neg dTimesAPlusBTimesLogarithm)))] }

noncomputable def rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.conditions
      rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.body rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.result rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms, rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion, logarithmPowerTimesSinhOfLogarithmRule, logarithmPowerTimesHyperbolicOfLogarithmRule,
    logarithmPowerTimesHyperbolicOfLogarithm, powerQOfHTimesLogarithmTerm, dTimesAPlusBTimesLogarithm,
    Toolkit.productExpression, Toolkit.sumExpression, powerExpression, Toolkit.logarithmExpression,
    variableExpression, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Function.update, L.fn.sinh_exp, ← L.fn.exp_neg] at hF ⊢
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads], fun E _ =>
    rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads], fun E _ =>
    rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Use the two exponentials of the original argument, without opening either logarithm. -/
def rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms : CalculusRule := { rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion with
  id := "integration.rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m:28"
  conditions := []
  result := .app2 .mul (.pow (.int 2) (.int (-1))) (.app2 .add (.var "I1") (.var "I2"))
  integrals := [("I1", .app2 .mul powerQOfHTimesLogarithmTerm (.app1 .exp dTimesAPlusBTimesLogarithm)),
    ("I2", .app2 .mul powerQOfHTimesLogarithmTerm (.app1 .exp (.app1 .neg dTimesAPlusBTimesLogarithm)))] }

noncomputable def rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.conditions
      rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.body rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.result rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms, rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion, logarithmPowerTimesCoshOfLogarithmRule, logarithmPowerTimesHyperbolicOfLogarithmRule,
    logarithmPowerTimesHyperbolicOfLogarithm, powerQOfHTimesLogarithmTerm, dTimesAPlusBTimesLogarithm,
    Toolkit.productExpression, Toolkit.sumExpression, powerExpression, Toolkit.logarithmExpression,
    variableExpression, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Function.update, L.fn.cosh_exp, ← L.fn.exp_neg] at hF ⊢
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads], fun E _ =>
    rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads], fun E _ =>
    rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
