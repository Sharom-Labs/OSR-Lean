module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.1: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.3.1 #5 -/
def rubi01_03_01Rule003CubicPowerRewriting : CalculusRule where
  id := "integration.rubi01_03_01Rule003CubicPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "d", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))), (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))]
  priority := 203059
  description := "RUBI 1.3.1 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:5" "1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p.m#5"

noncomputable def rubi01_03_01Rule003CubicPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.3.2 #2 -/
def rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting : CalculusRule where
  id := "integration.rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["e", "f", "m", "a", "b", "d", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))), (.app2 .add (.app2 .mul (.int 3) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))]
  priority := 203069
  description := "RUBI 1.3.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p:2" "1 Algebraic functions/1.3 Miscellaneous/1.3.2 P(x) Q(x)^p.m#2"

noncomputable def rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.3.1 #19 -/
def rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting : CalculusRule where
  id := "integration.rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.pow (.var "c") (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .add (.pow (.var "c") (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["e", "f", "m", "a", "b", "c", "d", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.pow (.var "c") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.var "b") (.int 3))) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 18) (.var "a")) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 27)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.app2 .add (.pow (.var "c") (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x"))), (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d")))) (.var "x")))]
  priority := 203075
  description := "RUBI 1.3.1 #19"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:19" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#19"

noncomputable def rubi01_03_01Rule019LinearPowerTimesCubicPowerRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
