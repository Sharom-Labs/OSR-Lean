module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section

/-! # Rubi section 1.1.3.3: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.3.3 #73 -/
def rubi01_01_03_03Rule073TwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_03_03Rule073TwoBinomialPowersRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m:73"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "mn")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")])))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")])))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))) (.int (-1)))))]
  independent := ["a", "b", "n", "p", "c", "d", "mn", "q"]
  conditions := [.int (.fn "k" (.args [(.var "q")])),
    .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  priority := 201190
  description := "Rubi 4.17.3.0 1.1.3.3 #73"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#73"

/-- The heads `rubi01_01_03_03Rule073TwoBinomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_03Rule073TwoBinomialPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.3.3 #57 -/
def rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "mn")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")])))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")])))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "q")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))) (.int (-1)))))]
  independent := ["a", "b", "n", "p", "c", "d", "mn", "q"]
  conditions := [.int (.fn "k" (.args [(.var "q")])),
    .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  priority := 201192
  description := "RUBI 1.1.3.3 #57"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:57" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#57"

/-- The heads `rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
