module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.3.8: the power of a multiple of x, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.8 #6 with absolute values: |x| -/
def rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.pow (.app1 .abs (.var "x")) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "n", "a", "b", "p"]
  conditions := []
  priority := 201389
  description := "RUBI 1.1.3.8 #6, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:6" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p.m#6"

/-- The heads of `rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.1.3.8 #11 with absolute values: |x| -/
def rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.pow (.app1 .abs (.var "x")) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "a", "b", "n", "p"]
  conditions := []
  priority := 201406
  description := "RUBI 1.1.3.8 #11, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:11" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p.m#11"

/-- The heads of `rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.1.3.8 #13 with absolute values: |x| -/
def rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingCorrected : CalculusRule where
  id := "integration.rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.pow (.app1 .abs (.var "x")) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "n", "a", "b", "p"]
  conditions := []
  priority := 201408
  description := "RUBI 1.1.3.8 #13, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:13" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p.m#13"

/-- The heads of `rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingCorrected`. -/
noncomputable def rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingCorrected.heads : List HeadSemantics := []

end OSR.Rubi
