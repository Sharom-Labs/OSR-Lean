module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Replace hyperbolic bases by exponentials without splitting their powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem hyperbolic_exp_bases [CharZero 𝕜] (L : InterpretationLaws I P) (u : 𝕜) :
    (I.exp u - I.exp (-u)) * 2⁻¹ = I.fn .sinh u ∧
    (I.exp u + I.exp (-u)) * 2⁻¹ = I.fn .cosh u := by
  rw [L.fn.sinh_exp, L.fn.cosh_exp, L.fn.exp_neg]
  exact ⟨rfl, rfl⟩

/-- Rewrite the function inside its original power, leaving the exponential weight unchanged. -/
def rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase : CalculusRule :=
  let u : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
  let sh : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_07Rule009ExpTimesSinhPowerRewriting with
    id := "integration.rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul
      (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
      (.pow (sh) (.var "n")))] }

def rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase.conditions rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase.body
      rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase.result rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase, rubi06_07_07Rule009ExpTimesSinhPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exp_bases L u).1,
    fun u => (hyperbolic_exp_bases L u).2] at hF ⊢
  tauto

theorem rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase.heads rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase.heads rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_07Rule009ExpTimesSinhPowerRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Rewrite the function inside its original power, leaving the exponential weight unchanged. -/
def rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase : CalculusRule :=
  let u : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
  let ch : Expr := .app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_07Rule010ExpTimesCoshPowerRewriting with
    id := "integration.rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul
      (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
      (.pow (ch) (.var "n")))] }

def rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase.conditions rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase.body
      rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase.result rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase, rubi06_07_07Rule010ExpTimesCoshPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exp_bases L u).1,
    fun u => (hyperbolic_exp_bases L u).2] at hF ⊢
  tauto

theorem rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase.heads rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase.heads rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_07Rule010ExpTimesCoshPowerRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Rewrite the function inside its original power, leaving the exponential weight unchanged. -/
def rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase : CalculusRule :=
  let u : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
  let sh : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let ch : Expr := .app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_07Rule011ExpTimesTanhPowerRewriting with
    id := "integration.rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul
      (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
      (.pow (.app2 .mul sh (.pow ch (.int (-1)))) (.var "n")))] }

def rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase.conditions rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase.body
      rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase.result rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase, rubi06_07_07Rule011ExpTimesTanhPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exp_bases L u).1,
    fun u => (hyperbolic_exp_bases L u).2] at hF ⊢
  have hD := L.fn.tanh_ne _ hF.2.1
  simp only [L.pow.pow_neg_one, L.fn.tanh_eq] at hF ⊢
  simp only [hD, true_and]
  tauto

theorem rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase.heads rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase.heads rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_07Rule011ExpTimesTanhPowerRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Rewrite the function inside its original power, leaving the exponential weight unchanged. -/
def rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase : CalculusRule :=
  let u : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
  let sh : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let ch : Expr := .app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_07Rule012ExpTimesCothPowerRewriting with
    id := "integration.rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul
      (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
      (.pow (.app2 .mul ch (.pow sh (.int (-1)))) (.var "n")))] }

def rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase.conditions rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase.body
      rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase.result rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase, rubi06_07_07Rule012ExpTimesCothPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exp_bases L u).1,
    fun u => (hyperbolic_exp_bases L u).2] at hF ⊢
  have hD := L.fn.coth_ne _ hF.2.1
  simp only [L.pow.pow_neg_one, L.fn.coth_eq] at hF ⊢
  simp only [hD, true_and]
  tauto

theorem rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase.heads rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase.heads rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_07Rule012ExpTimesCothPowerRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Rewrite the function inside its original power, leaving the exponential weight unchanged. -/
def rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase : CalculusRule :=
  let u : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
  let ch : Expr := .app2 .mul (.app2 .add (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_07Rule023ExpTimesSechPowerRewriting with
    id := "integration.rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul
      (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
      (.pow (.pow ch (.int (-1))) (.var "n")))] }

def rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase.conditions rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase.body
      rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase.result rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase, rubi06_07_07Rule023ExpTimesSechPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exp_bases L u).1,
    fun u => (hyperbolic_exp_bases L u).2] at hF ⊢
  have hD := L.fn.sech_ne _ hF.2.1
  simp only [L.pow.pow_neg_one, L.fn.sech_eq] at hF ⊢
  simp only [hD, true_and]
  tauto

theorem rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase.heads rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase.heads rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_07Rule023ExpTimesSechPowerRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Rewrite the function inside its original power, leaving the exponential weight unchanged. -/
def rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase : CalculusRule :=
  let u : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
  let sh : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_07Rule024ExpTimesCschPowerRewriting with
    id := "integration.rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul
      (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
      (.pow (.pow sh (.int (-1))) (.var "n")))] }

def rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase.heads : List HeadSemantics := []

private theorem rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase.conditions rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase.body
      rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase.result rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase, rubi06_07_07Rule024ExpTimesCschPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_exp_bases L u).1,
    fun u => (hyperbolic_exp_bases L u).2] at hF ⊢
  have hD := L.fn.csch_ne _ hF.2.1
  simp only [L.pow.pow_neg_one, L.fn.csch_eq] at hF ⊢
  simp only [hD, true_and]
  tauto

theorem rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase.heads rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase.heads rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase.heads], fun E _ =>
    rubi06_07_07Rule024ExpTimesCschPowerRewritingWithUnsplitExponentialBase_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
