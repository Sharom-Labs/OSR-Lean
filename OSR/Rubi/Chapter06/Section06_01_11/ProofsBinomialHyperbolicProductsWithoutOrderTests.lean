module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter06.Section06_01_11.StatedRules001To022
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Commute the hyperbolic factor without splitting a power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The rewrite commutes factors and does not touch their powers. -/
def rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests : CalculusRule := { rubi06_01_11Rule001BinomialPowerTimesSinhRewriting with
  id := "integration.rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests"
  conditions := []
  offCutReal := []
  offCutComplex := [] }

def rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests.heads : List HeadSemantics := []

private theorem rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests.conditions rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests.body
      rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests.result rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests, rubi06_01_11Rule001BinomialPowerTimesSinhRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, mul_comm] at hF ⊢
  tauto

theorem rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests.heads rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests.heads], fun E _ =>
    rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests.heads rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests.heads], fun E _ =>
    rubi06_01_11Rule001BinomialPowerTimesSinhRewritingWithoutOrderTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- The rewrite commutes factors and does not touch their powers. -/
def rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests : CalculusRule := { rubi06_01_11Rule002BinomialPowerTimesCoshRewriting with
  id := "integration.rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests"
  conditions := []
  offCutReal := []
  offCutComplex := [] }

def rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests.heads : List HeadSemantics := []

private theorem rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests.conditions rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests.body
      rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests.result rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests, rubi06_01_11Rule002BinomialPowerTimesCoshRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, mul_comm] at hF ⊢
  tauto

theorem rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests.heads rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests.heads], fun E _ =>
    rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests.heads rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests.heads], fun E _ =>
    rubi06_01_11Rule002BinomialPowerTimesCoshRewritingWithoutOrderTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- The rewrite commutes factors and does not touch their powers. -/
def rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests : CalculusRule := { rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting with
  id := "integration.rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests"
  conditions := []
  offCutReal := []
  offCutComplex := [] }

def rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests.heads : List HeadSemantics := []

private theorem rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests.conditions rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests.body
      rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests.result rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests, rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, mul_comm] at hF ⊢
  tauto

theorem rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests.heads rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests.heads], fun E _ =>
    rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests.heads rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests.heads], fun E _ =>
    rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingWithoutOrderTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- The rewrite commutes factors and does not touch their powers. -/
def rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests : CalculusRule := { rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting with
  id := "integration.rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests"
  conditions := []
  offCutReal := []
  offCutComplex := [] }

def rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests.heads : List HeadSemantics := []

private theorem rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests.conditions rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests.body
      rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests.result rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests, rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, mul_comm] at hF ⊢
  tauto

theorem rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests.heads rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests.heads], fun E _ =>
    rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests.heads rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests.heads], fun E _ =>
    rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingWithoutOrderTests_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
