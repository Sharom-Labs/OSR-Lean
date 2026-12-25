module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.3.6: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.6 #2 with absolute values: |x| -/
def rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewritingCorrected : CalculusRule where
  id := "integration.rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p")) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["g", "m", "b", "n", "p", "c", "d", "q", "e", "f", "r"]
  conditions := []
  priority := 201292
  description := "RUBI 1.1.3.6 #2, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:2" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#2"

/-- The heads of `rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewritingCorrected`. -/
noncomputable def rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.1.3.6 #31 with absolute values: |x| and |d + c x^n| -/
def rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrected : CalculusRule where
  id := "integration.rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "mn")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.fn "k" (.args [(.var "q")])) (.var "n")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "q"))))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "q"))))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.var "q"))))]
  independent := ["m", "a", "b", "n", "p", "c", "d", "mn", "q", "e", "f", "r"]
  conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .int (.fn "k" (.args [(.var "q")])),
    .nint (.var "q")]
  priority := 201325
  description := "RUBI 1.1.3.6 #31, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#31"

/-- The heads of `rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrected`. -/
noncomputable def rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrected.heads : List HeadSemantics := []

end OSR.Rubi
