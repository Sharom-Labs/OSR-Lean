module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_03_01.StatedRules002To018

@[expose] public section

/-!
# Rubi section 1.3.1: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.3.1 #14, with the expansion written out -/
def rubi01_03_01Rule014LinearPowerTimesCubicPowerUnevaluatedCorrected : CalculusRule := {rubi01_03_01Rule014LinearPowerTimesCubicPowerUnevaluated with
  id := "integration.rubi01_03_01Rule014LinearPowerTimesCubicPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p"))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.3.1 #14, with (a + b x + d x^3)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_03_01Rule014LinearPowerTimesCubicPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_03_01Rule014LinearPowerTimesCubicPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
