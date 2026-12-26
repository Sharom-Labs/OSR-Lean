module

public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030

@[expose] public section

/-! # Explicit binomial expansions of shifted inverse angles -/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.1.4 #28: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingWithBinomialExpansion : CalculusRule :=
  { rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting with
    id := "integration.rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x")))), (.var "n")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "n"), .ge (.var "n") (.int 0)] }

noncomputable def rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
