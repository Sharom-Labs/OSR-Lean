module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter06.Section06_01_11.StatedRules001To022
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Reverse a binomial inside its original power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem unseparated_binomial (L : InterpretationLaws I P) {x n : 𝕜}
    (a b : 𝕜) (hn : P.powDefined x n) :
    P.powDefined x (-n) ∧ P.pow x n * (b + a * P.pow x (-n)) = a + b * P.pow x n := by
  refine ⟨L.pow_neg_defined hn, ?_⟩
  rw [L.pow_neg hn, mul_add, mul_left_comm _ a, mul_inv_cancel₀ (L.pow_ne hn), mul_one, mul_comm _ b, add_comm]

/-- Expose the reciprocal order but keep the compensating factor inside the original power. -/
def rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial : CalculusRule := { rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting with
  id := "integration.rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial"
  conditions := []
  offCutReal := []
  offCutComplex := []
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul
    (.pow (.var "x") (.var "m"))
    (.pow (.app2 .mul (.pow (.var "x") (.var "n"))
      (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app1 .neg (.var "n")))))) (.var "p")))
    (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))] }

def rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial.heads : List HeadSemantics := []

private theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial.conditions rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial.body
      rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial.result rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial, rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, L.fn.sinh_def] at hF ⊢
  obtain ⟨hn', he⟩ := unseparated_binomial L _ _ hF.2.1
  rw [he]
  tauto

theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial.heads rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial.heads], fun E _ =>
    rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial.heads rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial.heads], fun E _ =>
    rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewritingWithUnsplitReversedBinomial_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Expose the reciprocal order but keep the compensating factor inside the original power. -/
def rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial : CalculusRule := { rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting with
  id := "integration.rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial"
  conditions := []
  offCutReal := []
  offCutComplex := []
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul
    (.pow (.var "x") (.var "m"))
    (.pow (.app2 .mul (.pow (.var "x") (.var "n"))
      (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app1 .neg (.var "n")))))) (.var "p")))
    (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))] }

def rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial.heads : List HeadSemantics := []

private theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial.conditions rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial.body
      rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial.result rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial, rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, L.fn.cosh_def] at hF ⊢
  obtain ⟨hn', he⟩ := unseparated_binomial L _ _ hF.2.1
  rw [he]
  tauto

theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial.heads rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial.heads], fun E _ =>
    rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial.heads rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial.heads], fun E _ =>
    rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewritingWithUnsplitReversedBinomial_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
