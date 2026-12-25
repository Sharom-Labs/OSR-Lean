module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter06.Section06_01_11.StatedRules001To022

@[expose] public section

/-!
# Rubi section 6.1.11: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the integral has
the expansion itself: a sum over binomial coefficients or over the coefficients of a polynomial, or a
quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.1.11 #1, with the expansion written out -/
def rubi06_01_11Rule001BinomialPowerTimesSinhRewritingCorrected : CalculusRule := {rubi06_01_11Rule001BinomialPowerTimesSinhRewriting with
  id := "integration.rubi06_01_11Rule001BinomialPowerTimesSinhRewritingCorrected"
  integrals := [("I1", .app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))), (.var "p")])) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 6.1.11 #1, with (a + b x^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi06_01_11Rule001BinomialPowerTimesSinhRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_11Rule001BinomialPowerTimesSinhRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.1.11 #2, with the expansion written out -/
def rubi06_01_11Rule002BinomialPowerTimesCoshRewritingCorrected : CalculusRule := {rubi06_01_11Rule002BinomialPowerTimesCoshRewriting with
  id := "integration.rubi06_01_11Rule002BinomialPowerTimesCoshRewritingCorrected"
  integrals := [("I1", .app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))), (.var "p")])) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 6.1.11 #2, with (a + b x^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi06_01_11Rule002BinomialPowerTimesCoshRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_11Rule002BinomialPowerTimesCoshRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.1.11 #11, with the expansion written out -/
def rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingCorrected : CalculusRule := {rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting with
  id := "integration.rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))), (.var "p")]))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 6.1.11 #11, with (a + b x^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 6.1.11 #12, with the expansion written out -/
def rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingCorrected : CalculusRule := {rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting with
  id := "integration.rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))), (.var "p")]))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 6.1.11 #12, with (a + b x^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
