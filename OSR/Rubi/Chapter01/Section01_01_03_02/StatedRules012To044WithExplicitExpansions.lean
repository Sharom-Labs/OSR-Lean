module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Heads.Polynomial
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules002To112AndUnreleasedRules107To108

@[expose] public section

/-!
# Rubi section 1.1.3.2: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.3.2 #44, with the expansion written out -/
def rubi01_01_03_02Rule044XPowerOverBinomialUnevaluatedCorrected : CalculusRule := {rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated with
  id := "integration.rubi01_01_03_02Rule044XPowerOverBinomialUnevaluatedCorrected"
  integrals := [("I1", .app2 .add (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]) (.args [(.var "x")])) (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]) (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .int (.var "n"),
    .ge (.var "n") (.int 0)]
  description := "RUBI 1.1.3.2 #44, with the quotient of x^m by a + b x^n, plus the remainder divided by a + b x^n"}

/-- The heads `rubi01_01_03_02Rule044XPowerOverBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule044XPowerOverBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.1.3.2 #12, with the expansion written out -/
def rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluated with
  id := "integration.rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.1.3.2 #12, with (a + b x^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
