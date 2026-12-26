module

public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter03.Section03_04.StatedRules006To027

@[expose] public section

/-! # Expand either binomial factor when its exponent is a natural number -/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.4 #26: multiply out the algebraic binomial by the finite binomial sum. -/
def rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithAlgebraicBinomialExpansion : CalculusRule :=
  { rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting with
    id := "integration.rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithAlgebraicBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "f"), (.app2 .mul (.var "g") (.pow (.var "x") (.var "s"))), (.var "r")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))))]
    offCutComplex := []
    description := "Multiply out the algebraic binomial by the finite binomial sum"
    conditions := [.int (.var "r"), .ge (.var "r") (.int 0)] }

noncomputable def rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithAlgebraicBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 3.4 #26: multiply out the shifted function by the finite binomial sum. -/
def rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithShiftedFunctionExpansion : CalculusRule :=
  { rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting with
    id := "integration.rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithShiftedFunctionExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))), (.var "q")]))))]
    offCutComplex := []
    description := "Multiply out the shifted function by the finite binomial sum"
    conditions := [.int (.var "q"), .ge (.var "q") (.int 0)] }

noncomputable def rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithShiftedFunctionExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
