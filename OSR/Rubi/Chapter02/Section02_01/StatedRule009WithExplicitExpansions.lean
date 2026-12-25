module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter02.Section02_01.StatedRules002To015

@[expose] public section

/-!
# Rubi section 2.1: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the integral has
the expansion itself: a sum over binomial coefficients or over the coefficients of a polynomial, or a
quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 2.1 #9, with the expansion written out -/
def rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected : CalculusRule := {rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluated with
  id := "integration.rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 2.1 #9, with (a + b F^(g (e + f x))^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
