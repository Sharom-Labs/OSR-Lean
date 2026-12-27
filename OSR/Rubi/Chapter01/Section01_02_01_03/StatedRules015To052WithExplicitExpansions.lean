module

public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules043To060WithPowersOfLinear

@[expose] public section

/-!
# Rubi section 1.2.1.3: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.1.3 #15, with the expansion written out -/
def rubi01_02_01_03Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedCorrected : CalculusRule := {rubi01_02_01_03Rule015TwoLinearPowersTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_03Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]) (.args []))])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.2.1.3 #15, with (a + b x + c x^2)^p written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_03Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

/-- RUBI 1.2.1.3 #52, with the expansion written out -/
def rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewritingCorrected : CalculusRule := {rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]) (.args []))])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]) (.args []))]
  description := "RUBI 1.2.1.3 #52, with (d + e x)^m (f + g x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewritingCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
