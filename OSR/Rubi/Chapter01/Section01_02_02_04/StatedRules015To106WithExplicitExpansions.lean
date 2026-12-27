module

public import OSR.Heads.Binomial
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To022OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules105To109AndUnreleasedRules090To091AndVersion4_16Rules007To043OfXPowerTimesPowersOfQuadraticBinomialAndQuartic

@[expose] public section

/-!
# Rubi section 1.2.2.4: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the integral has
the expansion itself: a sum over binomial coefficients or over the coefficients of a polynomial, or a
quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.2.4 #105, with the expansion written out -/
def rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.2.4 #105, with (a + b x^2 + c x^4)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_04Rule105XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.2.4 #106, with the expansion written out -/
def rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "p"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))) (.var "k")))]) (.args [(.int 0), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.2.4 #106, with (a + c x^4)^p multiplied out by the binomial theorem"}

/-- The heads `rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_04Rule106XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 1.2.2.4 #15, with the expansion written out -/
def rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.2.4 #15, with (a + b x^2 + c x^4)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_04Rule015XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.2.4 #16, with the expansion written out -/
def rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "p"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))) (.var "k")))]) (.args [(.int 0), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.2.4 #16, with (a + c x^4)^p multiplied out by the binomial theorem"}

/-- The heads `rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_04Rule016XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
