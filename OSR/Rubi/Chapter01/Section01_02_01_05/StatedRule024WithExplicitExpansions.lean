module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules001To058

@[expose] public section

/-!
# Rubi section 1.2.1.5: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the integral has
the expansion itself: a sum over binomial coefficients or over the coefficients of a polynomial, or a
quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.1.5 #24, with the expansion written out -/
def rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluatedCorrected : CalculusRule := {rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluated with
  id := "integration.rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]) (.args []))]
  description := "RUBI 1.2.1.5 #24, with (a + b x + c x^2)^p (g + h x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
