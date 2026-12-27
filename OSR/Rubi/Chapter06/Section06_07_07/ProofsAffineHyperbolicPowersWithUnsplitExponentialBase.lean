module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Exponential form of an affine hyperbolic base inside its original power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem hyperbolic_values_from_exponentials [CharZero 𝕜] (L : InterpretationLaws I P) (u : 𝕜) :
    (I.exp u - I.exp (-u)) * 2⁻¹ = I.fn .sinh u ∧
    (I.exp u + I.exp (-u)) * 2⁻¹ = I.fn .cosh u := by
  rw [L.fn.sinh_exp, L.fn.cosh_exp, L.fn.exp_neg]
  exact ⟨rfl, rfl⟩

/-- Replace the hyperbolic function without distributing the power of the affine base. -/
def rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase : CalculusRule :=
  let u : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
  let uExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting with
    id := "integration.rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") uExp)) (.var "n"))))] }

def rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase.heads : List HeadSemantics := []

private theorem rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase.conditions rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase.body
      rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase.result rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase, rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase.heads rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase.heads], fun E _ =>
    rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase.heads rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase.heads], fun E _ =>
    rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewritingWithUnsplitAffineBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Replace the hyperbolic function without distributing the power of the affine base. -/
def rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase : CalculusRule :=
  let u : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
  let uExp : Expr := .app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting with
    id := "integration.rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") uExp)) (.var "n"))))] }

def rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase.heads : List HeadSemantics := []

private theorem rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase.conditions rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase.body
      rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase.result rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase, rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase.heads rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase.heads], fun E _ =>
    rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase.heads rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase.heads], fun E _ =>
    rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewritingWithUnsplitAffineBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


end OSR.Rubi
