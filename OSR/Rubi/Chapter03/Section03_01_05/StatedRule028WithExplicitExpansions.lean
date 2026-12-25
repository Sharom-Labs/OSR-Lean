module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules003To050AndUnreleasedRules042To057

@[expose] public section

/-!
# Rubi section 3.1.5: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the integral has
the expansion itself: a sum over binomial coefficients or over the coefficients of a polynomial, or a
quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.1.5 #28, with the expansion written out -/
def rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluatedCorrected : CalculusRule := {rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluated with
  id := "integration.rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Polyx" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Polyx" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Polyx" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Polyx" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 3.1.5 #28, with Polyx(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
