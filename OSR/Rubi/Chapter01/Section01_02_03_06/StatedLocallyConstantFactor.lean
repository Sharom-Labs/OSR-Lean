module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.2.3.6: a locally constant factor taken out of the integral (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.2.3.6 #5 -/
def rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app2 .mul (.int 4) (.var "c")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n"))))]
  priority := 202992
  description := "RUBI 1.2.3.6 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#5"

/-- The heads `rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.2.3.6 #7 -/
def rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  independent := ["d", "m", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))]
  offCutComplex := [(.var "x")]
  priority := 202972
  description := "RUBI 1.2.3.6 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:7" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#7"

/-- The heads `rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.2.3.6 #17 -/
def rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  independent := ["d", "m", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))]
  offCutComplex := [(.var "x")]
  priority := 202988
  description := "RUBI 1.2.3.6 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:17" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#17"

/-- The heads `rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_06Rule023XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.2.3.6 #15 -/
def rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))]
  offCutComplex := [(.var "x")]
  priority := 202986
  description := "RUBI 1.2.3.6 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:15" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#15"

/-- The heads `rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_06Rule021XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.2.3.6 #13 -/
def rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .mul (.var "d") (.var "x")) (.int 2))) (.pow (.app2 .root (.var "x") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .defined (.app1 .ln (.var "d")),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 202984
  description := "RUBI 1.2.3.6 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:13" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#13"

/-- The heads `rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.2.3.6 #14 -/
def rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.var "x") (.int 2))) (.pow (.app2 .root (.app2 .mul (.var "d") (.var "x")) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .defined (.app1 .ln (.var "d")),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 202985
  description := "RUBI 1.2.3.6 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:14" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#14"

/-- The heads `rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
