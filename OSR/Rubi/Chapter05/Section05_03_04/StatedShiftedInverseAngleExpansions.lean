module

public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules001To012WithPowersOfLinearInArccotOrArctan
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules034To052WithPowersOfQuadraticBinomial

@[expose] public section

/-! # Explicit binomial expansions of shifted inverse angles -/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 5.3.4 #11: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewritingWithBinomialExpansion : CalculusRule :=
  { rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting with
    id := "integration.rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))), (.var "p")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 5.3.4 #12: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewritingWithBinomialExpansion : CalculusRule :=
  { rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting with
    id := "integration.rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))), (.var "p")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 5.3.4 #51: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingWithBinomialExpansion : CalculusRule :=
  { rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting with
    id := "integration.rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))), (.var "p")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 5.3.4 #52: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewritingWithBinomialExpansion : CalculusRule :=
  { rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting with
    id := "integration.rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))), (.var "p")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 5.3.4 #117: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingWithBinomialExpansion : CalculusRule :=
  { rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting with
    id := "integration.rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))), (.var "p")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 5.3.4 #118: expand the shifted angle by the binomial theorem, keeping the weight intact. -/
def rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewritingWithBinomialExpansion : CalculusRule :=
  { rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting with
    id := "integration.rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewritingWithBinomialExpansion"
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))), (.var "p")]))))]
    offCutComplex := []
    description := "Multiply out the shifted angle by the finite binomial sum"
    conditions := [.int (.var "p"), .ge (.var "p") (.int 0)] }

noncomputable def rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewritingWithBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
