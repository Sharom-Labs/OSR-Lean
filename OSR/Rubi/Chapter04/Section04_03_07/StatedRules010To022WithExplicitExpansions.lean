module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter04.Section04_03_07.StatedRules001To025

@[expose] public section

/-!
# Rubi section 4.3.7: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the integral has
the expansion itself: a sum over binomial coefficients or over the coefficients of a polynomial, or a
quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.3.7 #10, with the expansion written out -/
def rubi04_03_07Rule010SinPowerTimesPowerOfBinomialInTanUnevaluatedCorrected : CalculusRule := {rubi04_03_07Rule010SinPowerTimesPowerOfBinomialInTanUnevaluated with
  id := "integration.rubi04_03_07Rule010SinPowerTimesPowerOfBinomialInTanUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.3.7 #10, with (a + b (c tan[e + f x])^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi04_03_07Rule010SinPowerTimesPowerOfBinomialInTanUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule010SinPowerTimesPowerOfBinomialInTanUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 4.3.7 #15, with the expansion written out -/
def rubi04_03_07Rule015TanPowerTimesPowerOfBinomialInTanUnevaluatedCorrected : CalculusRule := {rubi04_03_07Rule015TanPowerTimesPowerOfBinomialInTanUnevaluated with
  id := "integration.rubi04_03_07Rule015TanPowerTimesPowerOfBinomialInTanUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.3.7 #15, with (a + b (c tan[e + f x])^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi04_03_07Rule015TanPowerTimesPowerOfBinomialInTanUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule015TanPowerTimesPowerOfBinomialInTanUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 4.3.7 #22, with the expansion written out -/
def rubi04_03_07Rule022SecPowerTimesPowerOfBinomialInTanUnevaluatedCorrected : CalculusRule := {rubi04_03_07Rule022SecPowerTimesPowerOfBinomialInTanUnevaluated with
  id := "integration.rubi04_03_07Rule022SecPowerTimesPowerOfBinomialInTanUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.3.7 #22, with (a + b (c tan[e + f x])^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi04_03_07Rule022SecPowerTimesPowerOfBinomialInTanUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule022SecPowerTimesPowerOfBinomialInTanUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
