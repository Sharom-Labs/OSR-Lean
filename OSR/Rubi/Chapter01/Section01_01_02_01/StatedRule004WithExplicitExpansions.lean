module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRules002To033

@[expose] public section

/-!
# Rubi section 1.1.2.1: integrals with the expansion written out

RUBI's results for these rules only name `ExpandIntegrand` or a similar function.  Here the
integral has the expansion itself: a sum over binomial coefficients or over the coefficients of a
polynomial, or a quotient and a remainder.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.2.1 #4, with the expansion written out -/
def rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedCorrected : CalculusRule := {rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedCorrected"
  integrals := [("I1", .bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "p"), (.var "k")])) (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "k"))))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.var "k")))]) (.args [(.int 0), (.var "p")]))]
  conditions := [.int (.var "p"),
    .ge (.var "p") (.int 0)]
  description := "RUBI 1.1.2.1 #4, with (a + b x^2)^p multiplied out by the binomial theorem"}

/-- The heads `rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedCorrected.heads : List HeadSemantics := [OSR.Heads.binomial, OSR.Heads.finiteSum]

end OSR.Rubi
