module

public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules001To020AndUnreleasedRules018To020

@[expose] public section

/-! # Expand either binomial factor when its exponent is a natural number -/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.1.3 #20: multiply out the algebraic binomial by the finite binomial sum. -/
def rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingWithAlgebraicBinomialExpansion : CalculusRule :=
  { rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingWithAlgebraicBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "d"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))), (.var "q")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
    offCutComplex := []
    description := "Multiply out the algebraic binomial by the finite binomial sum"
    conditions := [.int (.var "q"), .ge (.var "q") (.int 0)] }

noncomputable def rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingWithAlgebraicBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 3.1.3 #20: multiply out the shifted function by the finite binomial sum. -/
def rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingWithShiftedFunctionExpansion : CalculusRule :=
  { rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingWithShiftedFunctionExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))), (.var "p")]))))]
    offCutComplex := []
    description := "Multiply out the shifted function by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingWithShiftedFunctionExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
