module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.4.4: the power of a multiple of x, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.4.4 #2 with absolute values: |x| -/
def rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected : CalculusRule where
  id := "integration.rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.pow (.app1 .abs (.var "x")) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "n", "a", "j", "b", "p"]
  conditions := []
  priority := 201461
  description := "RUBI 1.1.4.4 #2, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:2" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p.m#2"

/-- The heads of `rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected`. -/
noncomputable def rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.1.4.4 #3 with absolute values: |x| -/
def rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected : CalculusRule where
  id := "integration.rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.pow (.app1 .abs (.var "x")) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "n", "a", "j", "b", "p"]
  conditions := []
  priority := 201462
  description := "RUBI 1.1.4.4 #3, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:3" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p.m#3"

/-- The heads of `rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected`. -/
noncomputable def rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.1.4.4 #5 with absolute values: |x| -/
def rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected : CalculusRule where
  id := "integration.rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.pow (.app1 .abs (.var "x")) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "n", "a", "j", "b", "p"]
  conditions := []
  priority := 201466
  description := "RUBI 1.1.4.4 #5, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:5" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p.m#5"

/-- The heads of `rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected`. -/
noncomputable def rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected.heads : List HeadSemantics := []

/-- RUBI 1.1.4.4 #6 with absolute values: |x| -/
def rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected : CalculusRule where
  id := "integration.rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.pow (.app1 .abs (.var "x")) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "n", "a", "j", "b", "p"]
  conditions := []
  priority := 201467
  description := "RUBI 1.1.4.4 #6, with absolute values"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:6" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p.m#6"

/-- The heads of `rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected`. -/
noncomputable def rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected.heads : List HeadSemantics := []

end OSR.Rubi
