module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Split the hyperbolic factor while keeping both weights and logarithms intact -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Use the two exponentials of the original argument, without opening either logarithm. -/
def rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms : CalculusRule :=
  let W : Expr := .app2 .mul (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))
    (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f")
      (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))
  let u : Expr := .app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b")
    (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) )
  { rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion with
  id := "integration.rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms"
  conditions := []
  offCutComplex := []
  result := .app2 .mul (.pow (.int 2) (.int (-1))) (.app2 .sub (.var "I1") (.var "I2"))
  integrals := [("I1", .app2 .mul W (.app1 .exp u)),
    ("I2", .app2 .mul W (.app1 .exp (.app1 .neg u)))] }

noncomputable def rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.conditions
      rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.body rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.result rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms, rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Function.update, L.fn.sinh_exp, ← L.fn.exp_neg] at hF ⊢
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads], fun E _ =>
    rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads], fun E _ =>
    rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


/-- Use the two exponentials of the original argument, without opening either logarithm. -/
def rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms : CalculusRule :=
  let W : Expr := .app2 .mul (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))
    (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f")
      (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))
  let u : Expr := .app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b")
    (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) )
  { rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion with
  id := "integration.rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms"
  conditions := []
  offCutComplex := []
  result := .app2 .mul (.pow (.int 2) (.int (-1))) (.app2 .add (.var "I1") (.var "I2"))
  integrals := [("I1", .app2 .mul W (.app1 .exp u)),
    ("I2", .app2 .mul W (.app1 .exp (.app1 .neg u)))] }

noncomputable def rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.conditions
      rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.body rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.result rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms, rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Function.update, L.fn.cosh_exp, ← L.fn.exp_neg] at hF ⊢
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads], fun E _ =>
    rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms.heads], fun E _ =>
    rubi06_07_08Rule030XPowerTimesPowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionWithUnsplitLogarithms_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


end OSR.Rubi
