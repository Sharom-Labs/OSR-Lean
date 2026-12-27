module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Hyperbolic powers with their exponential base kept intact -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem hyperbolic_exponential_bases [CharZero 𝕜] (L : InterpretationLaws I P) (u : 𝕜) :
    (I.exp u - I.exp (-u)) * 2⁻¹ = I.fn .sinh u ∧
    (I.exp u + I.exp (-u)) * 2⁻¹ = I.fn .cosh u := by
  rw [L.fn.sinh_exp, L.fn.cosh_exp, L.fn.exp_neg]
  exact ⟨rfl, rfl⟩

/-- Replace the hyperbolic base without distributing the outer power. -/
def rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase : CalculusRule :=
  let u : Expr := .app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))
  { rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting with
    id := "integration.rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase"
    conditions := []
    offCutComplex := []
    result := .var "I1"
    integrals := [("I1", .pow (.app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))) (.var "p"))] }

noncomputable def rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase.conditions
      rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase.body rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase.result rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase, rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exponential_bases L u).1] at hF ⊢
  tauto

theorem rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase.heads rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase.heads rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule001PowerOfSinhOfLogOfXPowerRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Replace the hyperbolic base without distributing the outer power. -/
def rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase : CalculusRule :=
  let u : Expr := .app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))
  { rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting with
    id := "integration.rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase"
    conditions := []
    offCutComplex := []
    result := .var "I1"
    integrals := [("I1", .pow (.app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))) (.var "p"))] }

noncomputable def rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase.conditions
      rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase.body rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase.result rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase, rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exponential_bases L u).2] at hF ⊢
  tauto

theorem rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase.heads rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase.heads rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule002PowerOfCoshOfLogOfXPowerRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Replace the hyperbolic base without distributing the outer power. -/
def rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase : CalculusRule :=
  let u : Expr := .app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x"))))
  { rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase"
    conditions := []
    offCutComplex := []
    result := .var "I1"
    integrals := [("I1", .pow (.app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))) (.var "p"))] }

noncomputable def rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase.conditions
      rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase.body rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase.result rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase, rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exponential_bases L u).1] at hF ⊢
  tauto

theorem rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule007PowerOfSinhOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Replace the hyperbolic base without distributing the outer power. -/
def rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase : CalculusRule :=
  let u : Expr := .app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x"))))
  { rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase"
    conditions := []
    offCutComplex := []
    result := .var "I1"
    integrals := [("I1", .pow (.app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))) (.var "p"))] }

noncomputable def rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase.conditions
      rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase.body rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase.result rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase, rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exponential_bases L u).2] at hF ⊢
  tauto

theorem rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule008PowerOfCoshOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Replace the hyperbolic base without distributing the outer power. -/
def rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase : CalculusRule :=
  let u : Expr := .app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x"))))
  let W := Expr.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")
  { rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase"
    conditions := []
    offCutComplex := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul W (.pow (.app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))) (.var "p")))] }

noncomputable def rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase.conditions
      rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase.body rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase.result rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase, rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exponential_bases L u).1] at hF ⊢
  tauto

theorem rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule019XPowerTimesPowerOfSinhOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Replace the hyperbolic base without distributing the outer power. -/
def rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase : CalculusRule :=
  let u : Expr := .app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x"))))
  let W := Expr.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")
  { rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase"
    conditions := []
    offCutComplex := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul W (.pow (.app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))) (.var "p")))] }

noncomputable def rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase.conditions
      rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase.body rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase.result rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase, rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exponential_bases L u).2] at hF ⊢
  tauto

theorem rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule020XPowerTimesPowerOfCoshOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Replace the hyperbolic base without distributing the outer power. -/
def rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase : CalculusRule :=
  let u : Expr := .app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x"))))
  { rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase"
    conditions := []
    offCutComplex := []
    result := .var "I1"
    integrals := [("I1", .pow (.pow (.app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))) (.int (-1))) (.var "p"))] }

noncomputable def rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase.conditions
      rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase.body rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase.result rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase, rubi06_07_08Rule039PowerOfSechOfLinearInLogRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exponential_bases L u).2] at hF ⊢
  have hne := L.fn.sech_ne _ hF.1.2
  simp only [L.fn.sech_eq] at hF ⊢
  tauto

theorem rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule039PowerOfSechOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Replace the hyperbolic base without distributing the outer power. -/
def rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase : CalculusRule :=
  let u : Expr := .app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x"))))
  { rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase"
    conditions := []
    offCutComplex := []
    result := .var "I1"
    integrals := [("I1", .pow (.pow (.app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))) (.int (-1))) (.var "p"))] }

noncomputable def rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase.conditions
      rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase.body rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase.result rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase, rubi06_07_08Rule040PowerOfCschOfLinearInLogRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exponential_bases L u).1] at hF ⊢
  have hne := L.fn.csch_ne _ hF.1.2
  simp only [L.fn.csch_eq] at hF ⊢
  tauto

theorem rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule040PowerOfCschOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Replace the hyperbolic base without distributing the outer power. -/
def rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase : CalculusRule :=
  let u : Expr := .app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x"))))
  let W := Expr.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")
  { rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase"
    conditions := []
    offCutComplex := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul W (.pow (.pow (.app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))) (.int (-1))) (.var "p")))] }

noncomputable def rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase.conditions
      rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase.body rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase.result rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase, rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exponential_bases L u).2] at hF ⊢
  have hne := L.fn.sech_ne _ hF.2.1.2
  simp only [L.fn.sech_eq] at hF ⊢
  tauto

theorem rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule045XPowerTimesPowerOfSechOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Replace the hyperbolic base without distributing the outer power. -/
def rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase : CalculusRule :=
  let u : Expr := .app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x"))))
  let W := Expr.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")
  { rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase"
    conditions := []
    offCutComplex := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul W (.pow (.pow (.app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))) (.int (-1))) (.var "p")))] }

noncomputable def rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase.conditions
      rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase.body rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase.result rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase, rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exponential_bases L u).1] at hF ⊢
  have hne := L.fn.csch_ne _ hF.2.1.2
  simp only [L.fn.csch_eq] at hF ⊢
  tauto

theorem rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase.heads rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase.heads], fun E _ =>
    rubi06_07_08Rule046XPowerTimesPowerOfCschOfLinearInLogRewritingWithExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
