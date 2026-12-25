module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules001To033

@[expose] public section

/-!
# Rubi section 1.1.2.2: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.2.2 #15, with the expansion written out -/
def rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluatedCorrected : CalculusRule := {rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated with
  id := "integration.rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluatedCorrected"
  integrals := [("I1", .app2 .add (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")])) (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.pow (.var "x") (.var "m")), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]) (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0)]
  description := "RUBI 1.1.2.2 #15, with the quotient of x^m by a + b x^2, plus the remainder divided by a + b x^2"}

/-- The heads `rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder]

/-- RUBI 1.1.2.2 #5, with the expansion written out -/
def rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "p"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.var "k")))]) (.args [(.int 0), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.1.2.2 #5, with (a + b x^2)^p multiplied out by the binomial theorem"}

/-- The heads `rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
