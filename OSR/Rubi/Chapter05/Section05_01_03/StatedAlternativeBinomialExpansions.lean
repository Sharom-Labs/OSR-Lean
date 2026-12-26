module

public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034

@[expose] public section

/-! # Expand either binomial factor when its exponent is a natural number -/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 5.1.3 #27: multiply out the algebraic binomial by the finite binomial sum. -/
def rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingWithAlgebraicBinomialExpansion : CalculusRule :=
  { rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting with
    id := "integration.rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingWithAlgebraicBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "d"), (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))), (.var "p")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
    offCutComplex := []
    description := "Multiply out the algebraic binomial by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingWithAlgebraicBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 5.1.3 #27: multiply out the shifted function by the finite binomial sum. -/
def rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingWithShiftedFunctionExpansion : CalculusRule :=
  { rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting with
    id := "integration.rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingWithShiftedFunctionExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x")))), (.var "n")]))))]
    offCutComplex := []
    description := "Multiply out the shifted function by the finite binomial sum"
    conditions := [.int (.var "n"), .ge (.var "n") (.int 0)] }

noncomputable def rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingWithShiftedFunctionExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 5.1.3 #28: multiply out the algebraic binomial by the finite binomial sum. -/
def rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingWithAlgebraicBinomialExpansion : CalculusRule :=
  { rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting with
    id := "integration.rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingWithAlgebraicBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "d"), (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))), (.var "p")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
    offCutComplex := []
    description := "Multiply out the algebraic binomial by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingWithAlgebraicBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 5.1.3 #28: multiply out the shifted function by the finite binomial sum. -/
def rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingWithShiftedFunctionExpansion : CalculusRule :=
  { rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting with
    id := "integration.rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingWithShiftedFunctionExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x")))), (.var "n")]))))]
    offCutComplex := []
    description := "Multiply out the shifted function by the finite binomial sum"
    conditions := [.int (.var "n"), .ge (.var "n") (.int 0)] }

noncomputable def rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingWithShiftedFunctionExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
