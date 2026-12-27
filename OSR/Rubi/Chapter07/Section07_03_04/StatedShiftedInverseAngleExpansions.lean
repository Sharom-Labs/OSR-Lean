module

public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules001To012WithPowersOfLinearInArccothOrArctanh
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules045To056WithPowersOfQuadraticBinomial

@[expose] public section

/-! # Explicit binomial expansions of shifted inverse angles -/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.3.4 #11: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewritingWithBinomialExpansion : CalculusRule :=
  { rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting with
    id := "integration.rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))), (.var "p")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 7.3.4 #12: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewritingWithBinomialExpansion : CalculusRule :=
  { rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting with
    id := "integration.rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))), (.var "p")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 7.3.4 #51: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingWithBinomialExpansion : CalculusRule :=
  { rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting with
    id := "integration.rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))), (.var "p")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 7.3.4 #52: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewritingWithBinomialExpansion : CalculusRule :=
  { rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting with
    id := "integration.rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))), (.var "p")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 7.3.4 #117: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingWithBinomialExpansion : CalculusRule :=
  { rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting with
    id := "integration.rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))), (.var "p")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 7.3.4 #118: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewritingWithBinomialExpansion : CalculusRule :=
  { rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting with
    id := "integration.rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))), (.var "p")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
