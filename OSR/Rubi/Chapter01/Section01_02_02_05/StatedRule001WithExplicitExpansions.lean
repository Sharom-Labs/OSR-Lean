module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_02_02_05.StatedRule001AndVersion4_16Rule002

@[expose] public section

/-!
# Rubi section 1.2.2.5: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.2.5 #1, with the expansion written out -/
def rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 1.2.2.5 #1, with Pq(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
