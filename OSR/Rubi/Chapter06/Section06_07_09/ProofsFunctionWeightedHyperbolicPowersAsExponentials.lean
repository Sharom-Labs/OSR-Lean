module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules057To063
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules086To087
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
def rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.fn "v" (.args [(.var "x")]))
  let uExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.fn "w" (.args [(.var "x")]))
  let vExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting with
    id := "integration.rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (uExp) (.var "p"))) (.pow (vExp) (.var "q"))))] }

def rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases.heads : List HeadSemantics := []

private theorem rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases.conditions rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases.body
      rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases.result rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases, rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases.heads rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases.heads rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_09Rule059XPowerTimesTwoPowersOfSinhOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Use the exponential identities without distributing either outer power. -/
def rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.fn "v" (.args [(.var "x")]))
  let uExp : Expr := .app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.fn "w" (.args [(.var "x")]))
  let vExp : Expr := .app2 .mul (.app2 .add (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting with
    id := "integration.rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (uExp) (.var "p"))) (.pow (vExp) (.var "q"))))] }

def rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads : List HeadSemantics := []

private theorem rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases.conditions rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases.body
      rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases.result rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases, rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_09Rule060XPowerTimesTwoPowersOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Use the exponential identities without distributing either outer power. -/
def rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.fn "v" (.args [(.var "x")]))
  let uExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.fn "w" (.args [(.var "x")]))
  let vExp : Expr := .app2 .mul (.app2 .add (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting with
    id := "integration.rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (uExp) (.var "p"))) (.pow (vExp) (.var "q"))))] }

def rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads : List HeadSemantics := []

private theorem rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.conditions rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.body
      rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.result rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases, rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_09Rule063XPowerTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Use the exponential identities without distributing either outer power. -/
def rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  let uExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
  let vExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting with
    id := "integration.rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (uExp) (.var "m"))) (.pow (vExp) (.var "n"))))] }

def rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.heads : List HeadSemantics := []

private theorem rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.conditions rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.body
      rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.result rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases, rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.heads rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.heads rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_09Rule086FunctionTimesTwoSinhPowersRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Use the exponential identities without distributing either outer power. -/
def rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  let uExp : Expr := .app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
  let vExp : Expr := .app2 .mul (.app2 .add (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting with
    id := "integration.rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (uExp) (.var "m"))) (.pow (vExp) (.var "n"))))] }

def rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.heads : List HeadSemantics := []

private theorem rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.conditions rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.body
      rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.result rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases, rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.heads rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.heads rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_09Rule087FunctionTimesTwoCoshPowersRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
