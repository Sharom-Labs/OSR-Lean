module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules027To044

@[expose] public section

/-!
# Rubi section 1.2.2.2: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.2.2 #27, with the expansion written out -/
def rubi01_02_02_02Rule027XPowerOverQuarticTrinomialUnevaluatedCorrected : CalculusRule := {rubi01_02_02_02Rule027XPowerOverQuarticTrinomialUnevaluated with
  id := "integration.rubi01_02_02_02Rule027XPowerOverQuarticTrinomialUnevaluatedCorrected"
  integrals := [("I1", .app2 .add (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]) (.args [(.var "x")])) (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]) (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 1.2.2.2 #27, with the quotient of x^m by a + b x^2 + c x^4, plus the remainder divided by a + b x^2 + c x^4"}

/-- The heads `rubi01_02_02_02Rule027XPowerOverQuarticTrinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_02Rule027XPowerOverQuarticTrinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.2.2.2 #15, with the expansion written out -/
def rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.2.2 #15, with (a + b x^2 + c x^4)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.2.2 #2, with the expansion written out -/
def rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.2.2 #2, with (a + b x^2 + c x^4)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_02Version4_16Rule002XPowerTimesQuarticTrinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
