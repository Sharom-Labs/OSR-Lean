module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045

@[expose] public section

/-!
# Rubi section 3.5: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the integral has
the expansion itself: a sum over binomial coefficients or over the coefficients of a polynomial, or a
quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.5 #22, with the expansion written out -/
def rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewritingCorrected : CalculusRule := {rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting with
  id := "integration.rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewritingCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))), (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))), (.var "p")]))) (.pow (.var "x") (.int (-1))))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 3.5 #22, with (a x^m + b ln[c x^n]^q)^p multiplied out by the binomial theorem"}

/-- The heads `rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
