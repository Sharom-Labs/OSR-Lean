module

public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules002To029AndUnreleasedRules024To027

@[expose] public section

/-! # Expand either binomial factor when its exponent is a natural number -/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.1.4 #27: multiply out the algebraic binomial by the finite binomial sum. -/
def rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewritingWithAlgebraicBinomialExpansion : CalculusRule :=
  { rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewritingWithAlgebraicBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "d"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))), (.var "q")]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
    offCutComplex := []
    description := "Multiply out the algebraic binomial by the finite binomial sum"
    conditions := [.int (.var "q"), .ge (.var "q") (.int 0)] }

noncomputable def rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewritingWithAlgebraicBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 3.1.4 #27: distribute the original weight across the two terms of the linear logarithm. -/
def rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewritingWithShiftedFunctionExpansion : CalculusRule :=
  { rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewritingWithShiftedFunctionExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.var "a")) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
    offCutComplex := []
    description := "Distribute the original weight across the two terms of the linear logarithm"
    conditions := [] }

/-- RUBI 3.1.4 #29: multiply out the algebraic binomial by the finite binomial sum. -/
def rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingWithAlgebraicBinomialExpansion : CalculusRule :=
  { rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingWithAlgebraicBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "d"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))), (.var "q")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
    offCutComplex := []
    description := "Multiply out the algebraic binomial by the finite binomial sum"
    conditions := [.int (.var "q"), .ge (.var "q") (.int 0)] }

noncomputable def rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingWithAlgebraicBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 3.1.4 #29: multiply out the shifted function by the finite binomial sum. -/
def rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingWithShiftedFunctionExpansion : CalculusRule :=
  { rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingWithShiftedFunctionExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))), (.var "p")]))))]
    offCutComplex := []
    description := "Multiply out the shifted function by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingWithShiftedFunctionExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
