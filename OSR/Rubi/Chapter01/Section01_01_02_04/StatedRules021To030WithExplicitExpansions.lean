module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules028To067

@[expose] public section

/-!
# Rubi section 1.1.2.4: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.2.4 #21, with the expansion written out -/
def rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluatedCorrected : CalculusRule := {rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluated with
  id := "integration.rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 1.1.2.4 #21, with (a + b x^2)^p (c + d x^2)^q written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule021XPowerTimesTwoQuadraticBinomialPowersUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.1.2.4 #30, with the expansion written out -/
def rubi01_01_02_04Rule030XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialUnevaluatedCorrected : CalculusRule := {rubi01_01_02_04Rule030XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialUnevaluated with
  id := "integration.rubi01_01_02_04Rule030XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "p"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.var "k")))]) (.args [(.int 0), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.1.2.4 #30, with (a + b x^2)^p multiplied out by the binomial theorem"}

/-- The heads `rubi01_01_02_04Rule030XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule030XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
