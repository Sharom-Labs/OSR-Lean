module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.1.3.1: a locally constant factor taken out of the integral (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.1 #49 -/
def rubi01_01_03_01Rule052TwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_03_01Rule052TwoBinomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")))]
  independent := ["a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.app2 .mul (.var "b1") (.var "b2")) (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))]
  priority := 201009
  description := "RUBI 1.1.3.1 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:49" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#49"

/-- The heads `rubi01_01_03_01Rule052TwoBinomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule052TwoBinomialPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.3.1 #23 -/
def rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewriting : CalculusRule where
  id := "integration.rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.pow (.var "a") (.int (-1))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.pow (.var "a") (.int (-1))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.defined (.app1 .ln (.var "a")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.pow (.var "a") (.int (-1)))))]
  priority := 200989
  description := "RUBI 1.1.3.1 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:23" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#23"

noncomputable def rubi01_01_03_01Rule027OneOverSqrtQuarticBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.3.1 #1 -/
def rubi01_01_03_01Version4_16Rule001XPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_03_01Version4_16Rule001XPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.var "x") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))))]
  independent := ["b", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")]))]
  offCutComplex := [(.var "x")]
  priority := 201015
  description := "RUBI 1.1.3.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:1" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#1"

/-- The heads `rubi01_01_03_01Version4_16Rule001XPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Version4_16Rule001XPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.3.1 #35 -/
def rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewriting : CalculusRule where
  id := "integration.rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 3)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.int (-1))))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1)))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.int 3)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.int (-1))))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1)))))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.defined (.app1 .ln (.var "b")),
    .ne (.var "b") (.int 0),
    .ne (.var "a") (.int 0)]
  excluded := [(.var "x")]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.int (-1)))))]
  priority := 200992
  description := "RUBI 1.1.3.1 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:35" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#35"

/-- The heads `rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule030OneOverQuarticBinomialToThreeFourthsRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
