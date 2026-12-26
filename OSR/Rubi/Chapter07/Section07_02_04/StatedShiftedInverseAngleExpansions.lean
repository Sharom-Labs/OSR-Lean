module

public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055

@[expose] public section

/-! # Explicit binomial expansions of shifted inverse angles -/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.2.4 #53: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithBinomialExpansion : CalculusRule :=
  { rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting with
    id := "integration.rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x")))), (.var "n")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "n"), .ge (.var "n") (.int 0)] }

noncomputable def rubi07_02_04Rule053XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
