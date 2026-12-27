module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Hyperbolic quotients of logarithmic arguments, without split powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem hyperbolic_exp_bases [CharZero 𝕜] (L : InterpretationLaws I P) (u : 𝕜) :
    (I.exp u - I.exp (-u)) * 2⁻¹ = I.fn .sinh u ∧
    (I.exp u + I.exp (-u)) * 2⁻¹ = I.fn .cosh u := by
  rw [L.fn.sinh_exp, L.fn.cosh_exp, L.fn.exp_neg]
  exact ⟨rfl, rfl⟩

/-- Rewrite the function inside its original power, leaving the logarithmic argument and any weight unchanged. -/
def rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase : CalculusRule :=
  let u : Expr := .app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x"))))
  let sh : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let ch : Expr := .app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", .pow (.app2 .mul sh (.pow ch (.int (-1)))) (.var "p"))] }

def rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.conditions rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.body
      rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.result rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase, rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exp_bases L u).1,
    fun u => (hyperbolic_exp_bases L u).2] at hF ⊢
  have hD := L.fn.tanh_ne _ hF.1.2
  simp only [L.pow.pow_neg_one, L.fn.tanh_eq] at hF ⊢
  simp only [hD, true_and]
  tauto

theorem rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.heads rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.heads rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Rewrite the function inside its original power, leaving the logarithmic argument and any weight unchanged. -/
def rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase : CalculusRule :=
  let u : Expr := .app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x"))))
  let sh : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let ch : Expr := .app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", .pow (.app2 .mul ch (.pow sh (.int (-1)))) (.var "p"))] }

def rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.conditions rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.body
      rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.result rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exp_bases L u).1,
    fun u => (hyperbolic_exp_bases L u).2] at hF ⊢
  have hD := L.fn.coth_ne _ hF.1.2
  simp only [L.pow.pow_neg_one, L.fn.coth_eq] at hF ⊢
  simp only [hD, true_and]
  tauto

theorem rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.heads rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.heads rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Rewrite the function inside its original power, leaving the logarithmic argument and any weight unchanged. -/
def rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase : CalculusRule :=
  let u : Expr := .app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x"))))
  let sh : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let ch : Expr := .app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul
      (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))
      (.pow (.app2 .mul sh (.pow ch (.int (-1)))) (.var "p")))] }

def rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.conditions rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.body
      rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.result rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase, rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exp_bases L u).1,
    fun u => (hyperbolic_exp_bases L u).2] at hF ⊢
  have hD := L.fn.tanh_ne _ hF.2.1.2
  simp only [L.pow.pow_neg_one, L.fn.tanh_eq] at hF ⊢
  simp only [hD, true_and]
  tauto

theorem rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.heads rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.heads rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Rewrite the function inside its original power, leaving the logarithmic argument and any weight unchanged. -/
def rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase : CalculusRule :=
  let u : Expr := .app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x"))))
  let sh : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let ch : Expr := .app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul
      (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))
      (.pow (.app2 .mul ch (.pow sh (.int (-1)))) (.var "p")))] }

def rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.conditions rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.body
      rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.result rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exp_bases L u).1,
    fun u => (hyperbolic_exp_bases L u).2] at hF ⊢
  have hD := L.fn.coth_ne _ hF.2.1.2
  simp only [L.pow.pow_neg_one, L.fn.coth_eq] at hF ⊢
  simp only [hD, true_and]
  tauto

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.heads rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.heads rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


end OSR.Rubi
