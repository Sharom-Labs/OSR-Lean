module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules029To050WithProductsOfHyperbolicFunctions
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules053To092WithFunctionsInPlaceOfConstants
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
def rubi06_07_09Rule041TwoSinhPowersRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  let uExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
  let vExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_09Rule041TwoSinhPowersRewriting with
    id := "integration.rubi06_07_09Rule041TwoSinhPowersRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (uExp) (.var "p")) (.pow (vExp) (.var "q"))))] }

private theorem rubi06_07_09Rule041TwoSinhPowersRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule041TwoSinhPowersRewritingWithUnsplitExponentialBases.conditions rubi06_07_09Rule041TwoSinhPowersRewritingWithUnsplitExponentialBases.body
      rubi06_07_09Rule041TwoSinhPowersRewritingWithUnsplitExponentialBases.result rubi06_07_09Rule041TwoSinhPowersRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_09Rule041TwoSinhPowersRewritingWithUnsplitExponentialBases, rubi06_07_09Rule041TwoSinhPowersRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_09Rule041TwoSinhPowersRewritingWithUnsplitExponentialBases_holds_real :
    rubi06_07_09Rule041TwoSinhPowersRewritingWithUnsplitExponentialBases.HoldsForAllExponents .real :=
  rubi06_07_09Rule041TwoSinhPowersRewritingWithUnsplitExponentialBases_holds_of_laws .real

theorem rubi06_07_09Rule041TwoSinhPowersRewritingWithUnsplitExponentialBases_holds_complex :
    rubi06_07_09Rule041TwoSinhPowersRewritingWithUnsplitExponentialBases.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule041TwoSinhPowersRewritingWithUnsplitExponentialBases_holds_of_laws .complex

/-- Use the exponential identities without distributing either outer power. -/
def rubi06_07_09Rule042TwoCoshPowersRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  let uExp : Expr := .app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
  let vExp : Expr := .app2 .mul (.app2 .add (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_09Rule042TwoCoshPowersRewriting with
    id := "integration.rubi06_07_09Rule042TwoCoshPowersRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (uExp) (.var "p")) (.pow (vExp) (.var "q"))))] }

private theorem rubi06_07_09Rule042TwoCoshPowersRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule042TwoCoshPowersRewritingWithUnsplitExponentialBases.conditions rubi06_07_09Rule042TwoCoshPowersRewritingWithUnsplitExponentialBases.body
      rubi06_07_09Rule042TwoCoshPowersRewritingWithUnsplitExponentialBases.result rubi06_07_09Rule042TwoCoshPowersRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_09Rule042TwoCoshPowersRewritingWithUnsplitExponentialBases, rubi06_07_09Rule042TwoCoshPowersRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_09Rule042TwoCoshPowersRewritingWithUnsplitExponentialBases_holds_real :
    rubi06_07_09Rule042TwoCoshPowersRewritingWithUnsplitExponentialBases.HoldsForAllExponents .real :=
  rubi06_07_09Rule042TwoCoshPowersRewritingWithUnsplitExponentialBases_holds_of_laws .real

theorem rubi06_07_09Rule042TwoCoshPowersRewritingWithUnsplitExponentialBases_holds_complex :
    rubi06_07_09Rule042TwoCoshPowersRewritingWithUnsplitExponentialBases.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule042TwoCoshPowersRewritingWithUnsplitExponentialBases_holds_of_laws .complex

/-- Use the exponential identities without distributing either outer power. -/
def rubi06_07_09Rule043SinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  let uExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
  let vExp : Expr := .app2 .mul (.app2 .add (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting with
    id := "integration.rubi06_07_09Rule043SinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (uExp) (.var "p")) (.pow (vExp) (.var "q"))))] }

private theorem rubi06_07_09Rule043SinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule043SinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.conditions rubi06_07_09Rule043SinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.body
      rubi06_07_09Rule043SinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.result rubi06_07_09Rule043SinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_09Rule043SinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases, rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_09Rule043SinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_real :
    rubi06_07_09Rule043SinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.HoldsForAllExponents .real :=
  rubi06_07_09Rule043SinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws .real

theorem rubi06_07_09Rule043SinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_complex :
    rubi06_07_09Rule043SinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule043SinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws .complex

/-- Use the exponential identities without distributing either outer power. -/
def rubi06_07_09Rule044CoshPowerTimesSinhPowerRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  let uExp : Expr := .app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
  let vExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting with
    id := "integration.rubi06_07_09Rule044CoshPowerTimesSinhPowerRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (uExp) (.var "p")) (.pow (vExp) (.var "q"))))] }

private theorem rubi06_07_09Rule044CoshPowerTimesSinhPowerRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule044CoshPowerTimesSinhPowerRewritingWithUnsplitExponentialBases.conditions rubi06_07_09Rule044CoshPowerTimesSinhPowerRewritingWithUnsplitExponentialBases.body
      rubi06_07_09Rule044CoshPowerTimesSinhPowerRewritingWithUnsplitExponentialBases.result rubi06_07_09Rule044CoshPowerTimesSinhPowerRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_09Rule044CoshPowerTimesSinhPowerRewritingWithUnsplitExponentialBases, rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_09Rule044CoshPowerTimesSinhPowerRewritingWithUnsplitExponentialBases_holds_real :
    rubi06_07_09Rule044CoshPowerTimesSinhPowerRewritingWithUnsplitExponentialBases.HoldsForAllExponents .real :=
  rubi06_07_09Rule044CoshPowerTimesSinhPowerRewritingWithUnsplitExponentialBases_holds_of_laws .real

theorem rubi06_07_09Rule044CoshPowerTimesSinhPowerRewritingWithUnsplitExponentialBases_holds_complex :
    rubi06_07_09Rule044CoshPowerTimesSinhPowerRewritingWithUnsplitExponentialBases.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule044CoshPowerTimesSinhPowerRewritingWithUnsplitExponentialBases_holds_of_laws .complex

/-- Use the exponential identities without distributing either outer power. -/
def rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.fn "v" (.args [(.var "x")]))
  let uExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.fn "v" (.args [(.var "x")]))
  let vExp : Expr := .app2 .mul (.app2 .add (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables with
    id := "integration.rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (uExp) (.var "p"))) (.pow (vExp) (.var "p")))] }

def rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads : List HeadSemantics := []

private theorem rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.conditions rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.body
      rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.result rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases, rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
