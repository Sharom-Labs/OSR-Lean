module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules005To030AndVersion4_16Rule008
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules003To028

@[expose] public section

/-!
# Rubi section 1.1.3.8: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.3.8 #5, with the expansion written out -/
def rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluated with
  id := "integration.rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 1.1.3.8 #5, with Pq(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_08Rule005XPowerTimesPolynomialTimesBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.3.8 #28, with the expansion written out -/
def rubi01_01_03_08Rule028XPowerTimesPolynomialTimesBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_01_03_08Rule028XPowerTimesPolynomialTimesBinomialPowerUnevaluated with
  id := "integration.rubi01_01_03_08Rule028XPowerTimesPolynomialTimesBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 1.1.3.8 #28, with Pq(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_03_08Rule028XPowerTimesPolynomialTimesBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_08Rule028XPowerTimesPolynomialTimesBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
