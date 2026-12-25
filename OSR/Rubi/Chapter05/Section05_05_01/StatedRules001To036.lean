module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 5.5.1 #1 -/
def rubi05_05_01Rule001ArcsecReduction : CalculusRule where
  id := "integration.rubi05_05_01Rule001ArcsecReduction"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:1"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "c") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["c"]
  priority := 206526
  description := "RUBI 5.5.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:1" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#1"

/-- RUBI 5.5.1 #2 -/
def rubi05_05_01Rule002ArccscReduction : CalculusRule where
  id := "integration.rubi05_05_01Rule002ArccscReduction"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["c"]
  priority := 206527
  description := "RUBI 5.5.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:2" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#2"

/-- RUBI 5.5.1 #3 -/
def rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule003PowerOfLinearInArcsecSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:3"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .sec (.var "x"))) (.app1 .tan (.var "x"))))]
  substs := [("I1", (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["a", "b", "c", "n"]
  priority := 206528
  description := "RUBI 5.5.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:3" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#3"

/-- RUBI 5.5.1 #4 -/
def rubi05_05_01Rule004PowerOfLinearInArccscSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule004PowerOfLinearInArccscSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:4"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .csc (.var "x"))) (.app1 .cot (.var "x"))))]
  substs := [("I1", (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["a", "b", "c", "n"]
  priority := 206529
  description := "RUBI 5.5.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:4" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#4"

/-- RUBI 5.5.1 #5 -/
def rubi05_05_01Rule005LinearInArcsecOverXSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule005LinearInArcsecOverXSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206530
  description := "RUBI 5.5.1 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:5" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#5"

/-- RUBI 5.5.1 #6 -/
def rubi05_05_01Rule006LinearInArccscOverXSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule006LinearInArccscOverXSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206531
  description := "RUBI 5.5.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:6" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#6"

/-- RUBI 5.5.1 #7 -/
def rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction : CalculusRule where
  id := "integration.rubi05_05_01Rule007XPowerTimesLinearInArcsecReduction"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2)) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "c"]
  conditions := [.ne (.var "m") (.int (-1))]
  priority := 206532
  description := "RUBI 5.5.1 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:7" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#7"

/-- RUBI 5.5.1 #8 -/
def rubi05_05_01Rule008XPowerTimesLinearInArccscReduction : CalculusRule where
  id := "integration.rubi05_05_01Rule008XPowerTimesLinearInArccscReduction"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2)) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "c"]
  conditions := [.ne (.var "m") (.int (-1))]
  priority := 206533
  description := "RUBI 5.5.1 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:8" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#8"

/-- RUBI 5.5.1 #9 -/
def rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.pow (.app1 .sec (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .tan (.var "x"))))]
  substs := [("I1", (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["m", "a", "b", "c", "n"]
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0))]
  priority := 206534
  description := "RUBI 5.5.1 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:9" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#9"

/-- RUBI 5.5.1 #10 -/
def rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.pow (.app1 .csc (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cot (.var "x"))))]
  substs := [("I1", (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  independent := ["m", "a", "b", "c", "n"]
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0))]
  priority := 206535
  description := "RUBI 5.5.1 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:10" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#10"

/-- RUBI 5.5.1 #13 -/
def rubi05_05_01Rule013LinearPowerTimesLinearInArcsecReduction : CalculusRule where
  id := "integration.rubi05_05_01Rule013LinearPowerTimesLinearInArcsecReduction"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "c"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206538
  description := "RUBI 5.5.1 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:13" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#13"

/-- RUBI 5.5.1 #14 -/
def rubi05_05_01Rule014LinearPowerTimesLinearInArccscReduction : CalculusRule where
  id := "integration.rubi05_05_01Rule014LinearPowerTimesLinearInArccscReduction"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "c"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206539
  description := "RUBI 5.5.1 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:14" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#14"

/-- RUBI 5.5.1 #15 -/
def rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.var "p")]
  priority := 206542
  description := "RUBI 5.5.1 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:15" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#15"

/-- RUBI 5.5.1 #16 -/
def rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.var "p")]
  priority := 206543
  description := "RUBI 5.5.1 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:16" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#16"

/-- RUBI 5.5.1 #17 -/
def rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.pow (.var "x") (.int 2)) (.int 2))) (.pow (.var "x") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.var "e") (.int 0),
    .gt (.int 0) (.var "d"),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206544
  description := "RUBI 5.5.1 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:17" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#17"

/-- RUBI 5.5.1 #18 -/
def rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.pow (.var "x") (.int 2)) (.int 2))) (.pow (.var "x") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.var "e") (.int 0),
    .gt (.int 0) (.var "d"),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206545
  description := "RUBI 5.5.1 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:18" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#18"

/-- RUBI 5.5.1 #19 -/
def rubi05_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  priority := 206546
  description := "RUBI 5.5.1 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:19" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#19"

/-- The heads `rubi05_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads : List HeadSemantics := []

/-- RUBI 5.5.1 #20 -/
def rubi05_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  priority := 206547
  description := "RUBI 5.5.1 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:20" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#20"

/-- The heads `rubi05_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads : List HeadSemantics := []

/-- RUBI 5.5.1 #21 -/
def rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction : CalculusRule where
  id := "integration.rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))]
  priority := 206548
  description := "RUBI 5.5.1 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:21" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#21"

/-- The heads `rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction` uses, with their registered meanings. -/
noncomputable def rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction.heads : List HeadSemantics := []

/-- RUBI 5.5.1 #22 -/
def rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction : CalculusRule where
  id := "integration.rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))]
  priority := 206549
  description := "RUBI 5.5.1 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:22" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#22"

/-- The heads `rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction` uses, with their registered meanings. -/
noncomputable def rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction.heads : List HeadSemantics := []

/-- RUBI 5.5.1 #23 -/
def rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.var "p")]
  priority := 206552
  description := "RUBI 5.5.1 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:23" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#23"

/-- RUBI 5.5.1 #24 -/
def rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.var "p")]
  priority := 206553
  description := "RUBI 5.5.1 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:24" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#24"

/-- RUBI 5.5.1 #25 -/
def rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.pow (.var "x") (.int 2)) (.int 2))) (.pow (.var "x") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
    .gt (.var "e") (.int 0),
    .gt (.int 0) (.var "d")]
  priority := 206554
  description := "RUBI 5.5.1 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:25" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#25"

/-- RUBI 5.5.1 #26 -/
def rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:26"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.pow (.var "x") (.int 2)) (.int 2))) (.pow (.var "x") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
    .gt (.var "e") (.int 0),
    .gt (.int 0) (.var "d")]
  priority := 206555
  description := "RUBI 5.5.1 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:26" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#26"

/-- RUBI 5.5.1 #27 -/
def rubi05_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  priority := 206556
  description := "RUBI 5.5.1 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:27" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#27"

/-- The heads `rubi05_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads : List HeadSemantics := []

/-- RUBI 5.5.1 #28 -/
def rubi05_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution : CalculusRule where
  id := "integration.rubi05_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "x") (.pow (.var "c") (.int (-1))))))) (.var "n"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  priority := 206557
  description := "RUBI 5.5.1 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:28" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#28"

/-- The heads `rubi05_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads : List HeadSemantics := []

/-- RUBI 5.5.1 #29 -/
def rubi05_05_01Rule035FunctionTimesPowerOfLinearInArcsecUnevaluated : CalculusRule where
  id := "integration.rubi05_05_01Rule035FunctionTimesPowerOfLinearInArcsecUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n"))))]
  independent := ["u", "a", "b", "c", "n"]
  priority := 206560
  description := "RUBI 5.5.1 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:29" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#29"

/-- RUBI 5.5.1 #30 -/
def rubi05_05_01Rule036FunctionTimesPowerOfLinearInArccscUnevaluated : CalculusRule where
  id := "integration.rubi05_05_01Rule036FunctionTimesPowerOfLinearInArccscUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "n"))))]
  independent := ["u", "a", "b", "c", "n"]
  priority := 206561
  description := "RUBI 5.5.1 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:30" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#30"

end

end OSR.Rubi
