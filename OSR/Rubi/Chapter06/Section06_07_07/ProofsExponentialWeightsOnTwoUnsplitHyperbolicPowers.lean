module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules037To044AndUnreleasedRules043To044
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules046To048
import OSR.FractionalPower.PrincipalValues.ExponentialBases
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
def rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
  let uExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))
  let vExp : Expr := .app2 .mul (.app2 .add (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting with
    id := "integration.rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (uExp) (.var "m"))) (.pow (vExp) (.var "n"))))] }

def rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads : List HeadSemantics := []

private theorem rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.conditions rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.body
      rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.result rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases, rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Use the exponential identities without distributing either outer power. -/
def rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
  let uExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))
  let vExp : Expr := .app2 .mul (.app2 .add (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting with
    id := "integration.rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (uExp) (.var "m"))) (.pow (vExp) (.var "n"))))] }

def rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads : List HeadSemantics := []

private theorem rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.conditions rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.body
      rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.result rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases, rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Use the exponential identities without distributing either outer power. -/
def rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases : CalculusRule :=
  let u : Expr := (.fn "v" (.args [(.var "x")]))
  let uExp : Expr := .app2 .mul (.app2 .sub (.app1 .exp u) (.app1 .exp (.app1 .neg u))) (.pow (.int 2) (.int (-1)))
  let v : Expr := (.fn "v" (.args [(.var "x")]))
  let vExp : Expr := .app2 .mul (.app2 .add (.app1 .exp v) (.app1 .exp (.app1 .neg v))) (.pow (.int 2) (.int (-1)))
  { rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting with
    id := "integration.rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases"
    conditions := []
    offCutComplex := []
    offCutReal := []
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (uExp) (.var "m"))) (.pow (vExp) (.var "n"))))] }

def rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads : List HeadSemantics := []

private theorem rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.conditions rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.body
      rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.result rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [-neg_add_rev, rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases, rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update, fun u => (hyperbolic_values_from_exponentials L u).1,
    fun u => (hyperbolic_values_from_exponentials L u).2] at hF ⊢
  tauto

theorem rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads], fun E _ =>
    rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


theorem rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases_holds_complex :
    rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.HoldsForAllExponentsWithHeads rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.heads], fun E _ => by
    refine ⟨(fun h => absurd rfl h), ?_, ?_⟩
    · intro _ _ _ _ e he
      cases he
    · intro env _ t hF
      have L := InterpretationLaws.complexWithHeads E
      have hd : ∀ v, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.varyingVariables
          (Function.update env "x" v) rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.body →
          HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.varyingVariables
            (Function.update env "x" v) (rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.integrals.head!).2 := by
        intro v hv
        simp [-neg_add_rev, rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases, rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting, CalculusRule.varyingVariables,
          CalculusRule.residualIntegralHoles, HasValueOffCuts, Expr.variesWith, Expr.varList, evalWithPowers, L.pow.pow_neg_one, L.fn.sinh_def, L.fn.cosh_def,
          fun u => (hyperbolic_values_from_exponentials L u).1,
          fun u => (hyperbolic_values_from_exponentials L u).2] at hv ⊢
        tauto
      refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
      · change i ∈ rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.integrals at hi
        have hi' : i = rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.integrals.head! := by simpa [rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases] using hi
        rw [hi']
        exact hF.mono hd
      · refine ⟨.of_forall fun _ => trivial, ?_⟩
        have h := hΦ rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases.integrals.head! (by simp [rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases])
        simpa [-neg_add_rev, rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingWithUnsplitExponentialBases, rubi06_07_07Rule048ExpOfFunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewriting, evalWithPowers, L.pow.pow_neg_one, assignmentWithIntegralValues, undefinedAtZerosOf, undefinedOnBranchCutsOf,
          fun u => (hyperbolic_values_from_exponentials L u).1,
          fun u => (hyperbolic_values_from_exponentials L u).2] using h⟩

end OSR.Rubi
