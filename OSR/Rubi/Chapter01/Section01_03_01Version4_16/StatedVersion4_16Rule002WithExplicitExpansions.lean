module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_03_01Version4_16.StatedVersion4_16Rule002

@[expose] public section

/-!
# Rubi section 1.3.1: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the integral has
the expansion itself: a sum over binomial coefficients or over the coefficients of a polynomial, or a
quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.3.1 #2, with the expansion written out -/
def rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluated with
  id := "integration.rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluatedCorrected"
  integrals := [("I1", .bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.fn "P" (.args [(.var "x")])) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.fn "P" (.args [(.var "x")])) (.var "p"))]) (.args []))]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.3.1 #2, with P(x)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
