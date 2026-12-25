module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052

@[expose] public section

/-!
# Rubi section 1.1.3.1: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.3.1 #2, with the expansion written out -/
def rubi01_01_03_01Rule002BinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_01_03_01Rule002BinomialPowerUnevaluated with
  id := "integration.rubi01_01_03_01Rule002BinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))]) (.args []))]))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0),
    .int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.1.3.1 #2, with (a + b x^n)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_03_01Rule002BinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule002BinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.3.1 #38, with the expansion written out -/
def rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_01_03_01Rule038BinomialPowerUnevaluated with
  id := "integration.rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))), (.var "p")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.1.3.1 #38, with (a + b x^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
