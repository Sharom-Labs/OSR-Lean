module

public import OSR.Heads.Binomial
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules038To065OfQuadraticBinomialPower

@[expose] public section

/-!
# Rubi section 1.1.2.9: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.2.9 #14, with the expansion written out -/
def rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "p"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.var "k")))]) (.args [(.int 0), (.var "p")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.1.2.9 #14, with (a + c x^2)^p multiplied out by the binomial theorem"}

/-- The heads `rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

/-- RUBI 1.1.2.9 #46, with the expansion written out -/
def rubi01_01_02_09Rule046LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingCorrected : CalculusRule := {rubi01_01_02_09Rule046LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_01_02_09Rule046LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingCorrected"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]) (.args [(.var "k")])) (.pow (.var "x") (.var "k")))]) (.args [(.int 0), (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]) (.args []))])))]
  conditions := [.int (.var "m"),
    .ge (.var "m") (.int 0),
    .defined (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))]) (.args []))]
  description := "RUBI 1.1.2.9 #46, with (d + e x)^m (f + g x) written as the sum of its coefficients times powers of x"}

/-- The heads `rubi01_01_02_09Rule046LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_09Rule046LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingCorrected.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polynomialDegree, OSR.Heads.finiteSum]

end OSR.Rubi
