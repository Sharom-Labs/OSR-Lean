module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_01_01_05.StatedRules001To007AndUnreleasedRules006To008AndVersion4_16Rules004To005

@[expose] public section

/-!
# Rubi section 1.1.1.5: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.1.5 #5, with the expansion written out -/
def rubi01_01_01_05Rule005PolynomialTimesTwoLinearPowersUnevaluatedCorrected : CalculusRule := {rubi01_01_01_05Rule005PolynomialTimesTwoLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_05Rule005PolynomialTimesTwoLinearPowersUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 1.1.1.5 #5, with Px(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_01_05Rule005PolynomialTimesTwoLinearPowersUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_05Rule005PolynomialTimesTwoLinearPowersUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.1.5 #5, with the expansion written out -/
def rubi01_01_01_05Version4_16Rule005PolynomialTimesTwoLinearPowersUnevaluatedCorrected : CalculusRule := {rubi01_01_01_05Version4_16Rule005PolynomialTimesTwoLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_05Version4_16Rule005PolynomialTimesTwoLinearPowersUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]
  description := "RUBI 1.1.1.5 #5, with Px(x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_01_05Version4_16Rule005PolynomialTimesTwoLinearPowersUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_05Version4_16Rule005PolynomialTimesTwoLinearPowersUnevaluatedCorrected.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
