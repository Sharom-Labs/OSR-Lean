module

public import OSR.Heads.Binomial
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To027OfQuadraticBinomialPowerTimesOrOverQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules028To063OfQuadraticBinomialTimesOrOverSqrtQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules088To114OfPowersOfQuadraticBinomialAndQuartic

@[expose] public section

/-!
# Rubi section 1.2.2.3: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.2.3 #53, with the expansion written out -/
def rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .add (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  conditions := []
  description := "RUBI 1.2.2.3 #53, with d and e x^2 times the other factor"}

/-- The heads `rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
def rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.2.3 #54, with the expansion written out -/
def rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .add (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  conditions := []
  description := "RUBI 1.2.2.3 #54, with d and e x^2 times the other factor"}

/-- The heads `rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
def rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := []

/-- RUBI 1.2.2.3 #110, with the expansion written out -/
def rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.2.3 #110, with (a + b x^2 + c x^4)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule110QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.2.3 #111, with the expansion written out -/
def rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "p"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))) (.var "k")))]) (.args [(.int 0), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.2.3 #111, with (a + c x^4)^p multiplied out by the binomial theorem"}

/-- The heads `rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule111QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 1.2.2.3 #5, with the expansion written out -/
def rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.2.3 #5, with (a + b x^2 + c x^4)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.2.3 #6, with the expansion written out -/
def rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "p"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))) (.var "k")))]) (.args [(.int 0), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.2.3 #6, with (a + c x^4)^p multiplied out by the binomial theorem"}

/-- The heads `rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
