module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.17.3.0 (pinned source), 2.3 #1, with its original independence condition. -/
def rubi02_03Version4_16Rule001ExpPowerClosedForm : CalculusRule where
  id := "integration.rubi02_03Version4_16Rule001ExpPowerClosedForm"
  legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:1"
  shape := .antideriv; x := "x"
  body := Toolkit.powerOfExponentialOfLinearInX
  result := Toolkit.productExpression Toolkit.powerOfExponentialOfLinearInX (Toolkit.reciprocalExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.variableExpression "n")) (.app1 .ln (Toolkit.variableExpression "F"))))
  independent := ["F", "a", "b", "c", "n"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 810
  description := "RUBI 2.3 #1: nested exponential with linear exponent"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi:2 Exponentials/2.3 Miscellaneous exponentials:1", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT" },
    { name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#1", revision := some "61e9c18ea248061cd83c67882f7c91a73cef912d", license := some "MIT" }] }

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 2.3 #6 -/
def rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm : CalculusRule where
  id := "integration.rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.app1 .ln (.app2 .mul (.var "d") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "n") (.int 1)) (.int (-1))))
  independent := ["F", "c", "a", "b", "d", "n", "e", "h", "f", "g"]
  conditions := [.eq (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "e")) (.app1 .ln (.var "F")))) (.int 0),
    .ne (.var "n") (.int (-1))]
  offCutComplex := [(.app2 .mul (.var "d") (.var "x"))]
  priority := 203424
  description := "RUBI 2.3 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:6" "2 Exponentials/2.3 Miscellaneous exponentials.m#6"

/-- The heads `rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm` uses, with their registered meanings. -/
noncomputable def rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads : List HeadSemantics := []

/-- RUBI 2.3 #7 -/
def rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm : CalculusRule where
  id := "integration.rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.app1 .ln (.app2 .mul (.var "d") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "n") (.int 1)) (.int (-1))))
  independent := ["m", "F", "c", "a", "b", "d", "n", "e", "h", "f", "g"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "h")) (.app2 .add (.var "n") (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "e")) (.app1 .ln (.var "F")))) (.int 0),
    .ne (.var "n") (.int (-1))]
  offCutComplex := [(.app2 .mul (.var "d") (.var "x"))]
  priority := 203425
  description := "RUBI 2.3 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:7" "2 Exponentials/2.3 Miscellaneous exponentials.m#7"

/-- The heads `rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm` uses, with their registered meanings. -/
noncomputable def rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 2.3 #61 -/
def rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting : CalculusRule where
  id := "integration.rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int (-1)) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))) (.int (-1)))))]
  independent := ["a", "b", "F", "v0", "v1", "c"]
  conditions := [.ne (.var "v1") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203428
  description := "RUBI 2.3 #61"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:61" "2 Exponentials/2.3 Miscellaneous exponentials.m#61"

/-- The heads `rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting` uses, with their registered meanings. -/
noncomputable def rubi02_03Version4_16Rule061FunctionOverLinearInExpRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
