module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_01_04_04.StatedRules001To011

@[expose] public section

/-!
# Rubi section 1.1.4.4: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.4.4 #10, with the expansion written out -/
def rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluatedCorrected : CalculusRule := {rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluated with
  id := "integration.rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 1.1.4.4 #10, with Pq(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.4.4 #11, with the expansion written out -/
def rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluatedCorrected : CalculusRule := {rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluated with
  id := "integration.rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 1.1.4.4 #11, with Pq(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
