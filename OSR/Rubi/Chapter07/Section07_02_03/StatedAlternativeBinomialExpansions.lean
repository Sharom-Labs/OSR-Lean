module

public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter07.Section07_02_03.StatedRules001To025

@[expose] public section

/-! # Expand either binomial factor when its exponent is a natural number -/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.2.3 #23: multiply out the algebraic binomial by the finite binomial sum. -/
def rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithAlgebraicBinomialExpansion : CalculusRule :=
  { rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting with
    id := "integration.rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithAlgebraicBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "d"), (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))), (.var "p")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
    offCutComplex := []
    description := "Multiply out the algebraic binomial by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithAlgebraicBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 7.2.3 #23: multiply out the shifted function by the finite binomial sum. -/
def rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithShiftedFunctionExpansion : CalculusRule :=
  { rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting with
    id := "integration.rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithShiftedFunctionExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x")))), (.var "n")]))))]
    offCutComplex := []
    description := "Multiply out the shifted function by the finite binomial sum"
    conditions := [.int (.var "n"), .ge (.var "n") (.int 0)] }

noncomputable def rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingWithShiftedFunctionExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
