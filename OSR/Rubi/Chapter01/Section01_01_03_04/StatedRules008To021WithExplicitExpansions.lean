module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071

@[expose] public section

/-!
# Rubi section 1.1.3.4: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the integral has
the expansion itself: a sum over binomial coefficients or over the coefficients of a polynomial, or a
quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.3.4 #8, with the expansion written out -/
def rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluatedCorrected : CalculusRule := {rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluated with
  id := "integration.rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))), (.var "p")]))) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "c"), (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 1.1.3.4 #8, with (a + b x^n)^p and (c + d x^n)^q multiplied out by the binomial theorem"}

/-- The heads `rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 1.1.3.4 #21, with the expansion written out -/
def rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluatedCorrected : CalculusRule := {rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluated with
  id := "integration.rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))]) (.args []))])))]
  conditions := [.int (.var "n"),
    .ge (.var "n") (.int 0),
    .int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.1.3.4 #21, with (a + b x^n)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
