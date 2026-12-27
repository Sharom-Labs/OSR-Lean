module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_06.StatedRules003To027AndUnreleasedRules026To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Exponential forms of two hyperbolic bases, with both powers kept intact -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem hyperbolic_values_from_exponentials [CharZero 𝕜] (L : InterpretationLaws I P) (u : 𝕜) :
    (I.exp u - I.exp (-u)) * 2⁻¹ = I.fn .sinh u ∧
    (I.exp u + I.exp (-u)) * 2⁻¹ = I.fn .cosh u := by
  rw [L.fn.sinh_exp, L.fn.cosh_exp, L.fn.exp_neg]
  exact ⟨rfl, rfl⟩

/-- Use the exponential identities without distributing either outer power. -/
def rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  let uExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  let vExp : Expr := .app2 .mul (.app2 .add (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting with
    id := "integration.rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (uExp) (.var "n"))) (.pow (vExp) (.var "p"))))] }

def rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads : List HeadSemantics := []

private theorem rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.conditions rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.body
      rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.result rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases, rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Use the exponential identities without distributing either outer power. -/
def rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  let uExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
  let vExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting with
    id := "integration.rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (uExp) (.var "p"))) (.pow (vExp) (.var "q"))))] }

def rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.heads : List HeadSemantics := []

private theorem rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.conditions rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.body
      rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.result rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases, rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.heads rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.heads rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Use the exponential identities without distributing either outer power. -/
def rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  let uExp : Expr := .app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
  let vExp : Expr := .app2 .mul (.app2 .add (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting with
    id := "integration.rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (uExp) (.var "p"))) (.pow (vExp) (.var "q"))))] }

def rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.heads : List HeadSemantics := []

private theorem rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.conditions rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.body
      rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.result rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases, rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.heads rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.heads rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Use the exponential identities without distributing either outer power. -/
def rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  let uExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
  let vExp : Expr := .app2 .mul (.app2 .add (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting with
    id := "integration.rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (uExp) (.var "p"))) (.pow (vExp) (.var "q"))))] }

def rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads : List HeadSemantics := []

private theorem rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.conditions rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.body
      rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.result rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases, rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
