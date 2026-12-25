module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi05_03_03Rule009LinearPowerTimesLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_03Rule009LinearPowerTimesLinearInArctanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m:9"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int (1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int (1)))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.pow (.var "c") (.int (2))) (.pow (.var "x") (.int (2))))) (.int (-1)))))]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "q"]
  priority := 5478
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- Integrate the release rule as printed under its source conditions. -/
def rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction : CalculusRule where
  id := "integration.rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.var "e") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "n", "d", "e"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2)))]
  priority := 5482
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#13", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction.heads : List HeadSemantics := []

def rubi05_03_03Rule017LinearPowerTimesLinearInArctanOfXPowerReduction : CalculusRule where
  id := "integration.rubi05_03_03Rule017LinearPowerTimesLinearInArctanOfXPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m:17"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.pow (.var "c") (.int (2))) (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2)))]
  priority := 5486
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#17", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi05_03_03Rule017LinearPowerTimesLinearInArctanOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_03Rule017LinearPowerTimesLinearInArctanOfXPowerReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.3 #1 -/
def rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction : CalculusRule where
  id := "integration.rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9617
  description := "RUBI 5.3.3 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:1" "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#1"

/-- The heads `rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.3 #13 -/
def rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "n", "d", "e"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2)))]
  priority := 9618
  description := "RUBI 5.3.3 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:13" "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#13"

/-- The heads `rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.3 #15 -/
def rubi05_03_03Rule017LinearPowerTimesLinearInArctanOfXPowerReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_03Rule017LinearPowerTimesLinearInArctanOfXPowerReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2)))]
  priority := 9619
  description := "RUBI 5.3.3 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:15" "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#15"

/-- The heads `rubi05_03_03Rule017LinearPowerTimesLinearInArctanOfXPowerReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_03Rule017LinearPowerTimesLinearInArctanOfXPowerReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 5.3.3 #9 -/
def rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy : CalculusRule where
  id := "integration.rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 9620
  description := "RUBI 5.3.3 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:9" "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#9"

/-- The heads `rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.3 #14 -/
def rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction : CalculusRule where
  id := "integration.rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "n", "d", "e"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))) (.int 2)))]
  priority := 15600
  description := "RUBI 5.3.3 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:14" "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#14"

/-- The heads `rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.3 #16 -/
def rubi05_03_03Rule018LinearPowerTimesLinearInArccotOfXPowerReduction : CalculusRule where
  id := "integration.rubi05_03_03Rule018LinearPowerTimesLinearInArccotOfXPowerReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))) (.int 2)))]
  priority := 15607
  description := "RUBI 5.3.3 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:16" "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#16"

/-- The heads `rubi05_03_03Rule018LinearPowerTimesLinearInArccotOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_03Rule018LinearPowerTimesLinearInArccotOfXPowerReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.3 #10 -/
def rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15613
  description := "RUBI 5.3.3 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:10" "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#10"

/-- The heads `rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 5.3.3 #2 -/
def rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction : CalculusRule where
  id := "integration.rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206152
  description := "RUBI 5.3.3 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:2" "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#2"

/-- The heads `rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.3 #11 -/
def rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReduction : CalculusRule where
  id := "integration.rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "q"),
    .ne (.var "q") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206161
  description := "RUBI 5.3.3 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:11" "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#11"

/-- The heads `rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.3 #12 -/
def rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReduction : CalculusRule where
  id := "integration.rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "q"),
    .ne (.var "q") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206162
  description := "RUBI 5.3.3 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:12" "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#12"

/-- The heads `rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReduction.heads : List HeadSemantics := []

/-- RUBI 5.3.3 #17 -/
def rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting : CalculusRule where
  id := "integration.rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))))]
  independent := ["d", "e", "m", "a", "b", "c", "n", "p"]
  priority := 206169
  description := "RUBI 5.3.3 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:17" "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#17"

/-- RUBI 5.3.3 #18 -/
def rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting : CalculusRule where
  id := "integration.rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))))]
  independent := ["d", "e", "m", "a", "b", "c", "n", "p"]
  priority := 206170
  description := "RUBI 5.3.3 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:18" "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#18"

/-- RUBI 5.3.3 #19 -/
def rubi05_03_03Rule021LinearPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated : CalculusRule where
  id := "integration.rubi05_03_03Rule021LinearPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["d", "e", "m", "a", "b", "c", "n", "p"]
  priority := 206171
  description := "RUBI 5.3.3 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:19" "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#19"

/-- RUBI 5.3.3 #20 -/
def rubi05_03_03Rule022LinearPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated : CalculusRule where
  id := "integration.rubi05_03_03Rule022LinearPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))))]
  independent := ["d", "e", "m", "a", "b", "c", "n", "p"]
  priority := 206172
  description := "RUBI 5.3.3 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:20" "5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p.m#20"

end

end OSR.Rubi
