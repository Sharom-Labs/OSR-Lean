module

public import OSR.HeadSemantics
public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015

@[expose] public section

/-!
# Rubi section 1.1.3.3: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the integral has
the expansion itself: a sum over binomial coefficients or over the coefficients of a polynomial, or a
quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.3.3 #1, with the expansion written out -/
def rubi01_01_03_03Rule001TwoBinomialPowersUnevaluatedCorrected : CalculusRule := {rubi01_01_03_03Rule001TwoBinomialPowersUnevaluated with
  id := "integration.rubi01_01_03_03Rule001TwoBinomialPowersUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))), (.var "p")])) (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "c"), (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))), (.var "q")])))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0),
    .int (.var "q"),
    .ge (.var "q") (.int 0)]
  description := "RUBI 1.1.3.3 #1, with (a + b x^n)^p and (c + d x^n)^q multiplied out by the binomial theorem"}

/-- The heads `rubi01_01_03_03Rule001TwoBinomialPowersUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_03Rule001TwoBinomialPowersUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

/-- RUBI 1.1.3.3 #64, with the expansion written out -/
def rubi01_01_03_03Rule064TwoBinomialPowersUnevaluatedCorrected : CalculusRule := {rubi01_01_03_03Rule064TwoBinomialPowersUnevaluated with
  id := "integration.rubi01_01_03_03Rule064TwoBinomialPowersUnevaluatedCorrected"
  integrals := [("I1", .app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "a"), (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))), (.var "p")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.1.3.3 #64, with (a + b x^n)^p multiplied out by the binomial theorem"}

/-- The heads `rubi01_01_03_03Rule064TwoBinomialPowersUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_03Rule064TwoBinomialPowersUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomialSum]

end OSR.Rubi
