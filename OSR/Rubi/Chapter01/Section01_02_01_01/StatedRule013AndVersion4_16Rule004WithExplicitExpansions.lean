module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRule012AndUnreleasedRule015AndVersion4_16Rules004To008

@[expose] public section

/-!
# Rubi section 1.2.1.1: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.1.1 #4, with the expansion written out -/
def rubi01_02_01_01Version4_16Rule004QuadraticPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_01_01Version4_16Rule004QuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_01Version4_16Rule004QuadraticPowerUnevaluatedCorrected"
  integrals := [("I1", .bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]) (.args []))]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.1.1 #4, with (a + b x + c x^2)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_01Version4_16Rule004QuadraticPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_01Version4_16Rule004QuadraticPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.1.1 #13, with the expansion written out -/
def rubi01_02_01_01Rule013QuadraticPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_01_01Rule013QuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_01Rule013QuadraticPowerUnevaluatedCorrected"
  integrals := [("I1", .bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]) (.args []))]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.1.1 #13, with (a + b x + c x^2)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_01Rule013QuadraticPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_01Rule013QuadraticPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
