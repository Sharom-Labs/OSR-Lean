module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.1.4.4: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.4.4 #2 -/
def rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting : CalculusRule where
  id := "integration.rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "n", "a", "j", "b", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")]))]
  offCutComplex := [(.var "x")]
  priority := 201461
  description := "RUBI 1.1.4.4 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:2" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p.m#2"

/-- The heads `rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.4.4 #3 -/
def rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting : CalculusRule where
  id := "integration.rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "n", "a", "j", "b", "p"]
  conditions := []
  offCutComplex := [(.var "x")]
  priority := 201462
  description := "RUBI 1.1.4.4 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:3" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p.m#3"

/-- The heads `rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.4.4 #5 -/
def rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting : CalculusRule where
  id := "integration.rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "n", "a", "j", "b", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")]))]
  offCutComplex := [(.var "x")]
  priority := 201466
  description := "RUBI 1.1.4.4 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:5" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p.m#5"

/-- The heads `rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.4.4 #6 -/
def rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting : CalculusRule where
  id := "integration.rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["c", "m", "n", "a", "j", "b", "p"]
  conditions := []
  offCutComplex := [(.var "x")]
  priority := 201467
  description := "RUBI 1.1.4.4 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:6" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p.m#6"

/-- The heads `rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
