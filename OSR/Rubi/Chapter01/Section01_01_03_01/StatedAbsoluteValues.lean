module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.3.1: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.1 #1 with absolute values: |x| -/
def rubi01_01_03_01Version4_16Rule001XPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_01_03_01Version4_16Rule001XPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p")) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p"))))]
  independent := ["b", "n", "p"]
  conditions := []
  priority := 201015
  description := "RUBI 1.1.3.1 #1, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:1" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#1"

/-- The heads of `rubi01_01_03_01Version4_16Rule001XPowerRewritingCorrected`. -/
noncomputable def rubi01_01_03_01Version4_16Rule001XPowerRewritingCorrected.heads : List HeadSemantics := []

end OSR.Rubi
