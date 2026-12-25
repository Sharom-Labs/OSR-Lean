module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter04.Section04_01_11.StatedRules001To022

@[expose] public section

/-!
# Rubi section 4.1.11: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the integral has
the expansion itself: a sum over binomial coefficients or over the coefficients of a polynomial, or a
quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.11 #1, with the expansion written out -/
def rubi04_01_11Rule001BinomialPowerTimesSinRewritingCorrected : CalculusRule := {rubi04_01_11Rule001BinomialPowerTimesSinRewriting with
  id := "integration.rubi04_01_11Rule001BinomialPowerTimesSinRewritingCorrected"
  integrals := [("I1", .app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))), (.var "p")])) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.11 #1, with (a + b x^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_11Rule001BinomialPowerTimesSinRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_11Rule001BinomialPowerTimesSinRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 4.1.11 #2, with the expansion written out -/
def rubi04_01_11Rule002BinomialPowerTimesCosRewritingCorrected : CalculusRule := {rubi04_01_11Rule002BinomialPowerTimesCosRewriting with
  id := "integration.rubi04_01_11Rule002BinomialPowerTimesCosRewritingCorrected"
  integrals := [("I1", .app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))), (.var "p")])) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.11 #2, with (a + b x^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_11Rule002BinomialPowerTimesCosRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_11Rule002BinomialPowerTimesCosRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 4.1.11 #11, with the expansion written out -/
def rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewritingCorrected : CalculusRule := {rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting with
  id := "integration.rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))), (.var "p")]))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.11 #11, with (a + b x^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 4.1.11 #12, with the expansion written out -/
def rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewritingCorrected : CalculusRule := {rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting with
  id := "integration.rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))), (.var "p")]))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 4.1.11 #12, with (a + b x^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
