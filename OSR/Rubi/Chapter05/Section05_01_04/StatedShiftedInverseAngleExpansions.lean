module

public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules039To060OfXPowerOverSqrtQuadraticBinomialAndGeneralForms

@[expose] public section

/-! # Explicit binomial expansions of shifted inverse angles -/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 5.1.4 #55: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingWithBinomialExpansion : CalculusRule :=
  { rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting with
    id := "integration.rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x")))), (.var "n")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "n"), .ge (.var "n") (.int 0)] }

noncomputable def rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 5.1.4 #56: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingWithBinomialExpansion : CalculusRule :=
  { rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting with
    id := "integration.rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x")))), (.var "n")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "n"), .ge (.var "n") (.int 0)] }

noncomputable def rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
