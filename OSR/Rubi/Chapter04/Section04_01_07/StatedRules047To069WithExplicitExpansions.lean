module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules007To074

@[expose] public section

/-!
# Rubi section 4.1.7: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the integral has
the expansion itself: a sum over binomial coefficients or over the coefficients of a polynomial, or a
quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.7 #55, with the expansion written out -/
def rubi04_01_07Rule055SinPowerTimesPowerOfBinomialInSinUnevaluatedCorrected : CalculusRule := {rubi04_01_07Rule055SinPowerTimesPowerOfBinomialInSinUnevaluated with
  id := "integration.rubi04_01_07Rule055SinPowerTimesPowerOfBinomialInSinUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.7 #55, with (a + b (c sin[e + f x])^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_07Rule055SinPowerTimesPowerOfBinomialInSinUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule055SinPowerTimesPowerOfBinomialInSinUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 4.1.7 #62, with the expansion written out -/
def rubi04_01_07Rule062CosPowerTimesPowerOfBinomialInSinUnevaluatedCorrected : CalculusRule := {rubi04_01_07Rule062CosPowerTimesPowerOfBinomialInSinUnevaluated with
  id := "integration.rubi04_01_07Rule062CosPowerTimesPowerOfBinomialInSinUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.7 #62, with (a + b (c sin[e + f x])^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_07Rule062CosPowerTimesPowerOfBinomialInSinUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule062CosPowerTimesPowerOfBinomialInSinUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 4.1.7 #69, with the expansion written out -/
def rubi04_01_07Rule069TanPowerTimesPowerOfBinomialInSinUnevaluatedCorrected : CalculusRule := {rubi04_01_07Rule069TanPowerTimesPowerOfBinomialInSinUnevaluated with
  id := "integration.rubi04_01_07Rule069TanPowerTimesPowerOfBinomialInSinUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.7 #69, with (a + b (c sin[e + f x])^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_07Rule069TanPowerTimesPowerOfBinomialInSinUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule069TanPowerTimesPowerOfBinomialInSinUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 4.1.7 #47, with the expansion written out -/
def rubi04_01_07Rule047PowerOfBinomialInSinUnevaluatedCorrected : CalculusRule := {rubi04_01_07Rule047PowerOfBinomialInSinUnevaluated with
  id := "integration.rubi04_01_07Rule047PowerOfBinomialInSinUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))), (.var "p")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.7 #47, with (a + b (c sin[e + f x])^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_07Rule047PowerOfBinomialInSinUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule047PowerOfBinomialInSinUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
