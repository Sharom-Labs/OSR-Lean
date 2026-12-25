module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules002To048
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules005To047

@[expose] public section

/-!
# Rubi section 1.1.3.7: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.3.7 #2, with the expansion written out -/
def rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated with
  id := "integration.rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 1.1.3.7 #2, with Pq(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.3.7 #46, with the expansion written out -/
def rubi01_01_03_07Rule046PolynomialTimesBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_01_03_07Rule046PolynomialTimesBinomialPowerUnevaluated with
  id := "integration.rubi01_01_03_07Rule046PolynomialTimesBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 1.1.3.7 #46, with Pq(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_03_07Rule046PolynomialTimesBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule046PolynomialTimesBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
