module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.2.4: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.4 #31 with absolute values: |x| -/
def rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.var "p")) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["e", "m", "b", "p", "c", "d", "q"]
  conditions := []
  priority := 200527
  description := "RUBI 1.1.2.4 #31, with absolute values"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:31" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m#31"

/-- The heads of `rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingCorrected.heads : List HeadSemantics := []

end OSR.Rubi
