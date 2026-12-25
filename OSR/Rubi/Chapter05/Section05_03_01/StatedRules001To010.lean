module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Rubi 5.3.1, release cell 6. -/
def rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting : CalculusRule where
  id := "integration.rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m:6"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.arctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (Toolkit.powerExpression (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",(Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.arctangentExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (Toolkit.productExpression (.int (-1)) (.var "n"))) (Toolkit.powerExpression (.var "c") (.int (-1))))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (1)), .int (.var "n"), .gt (.int (0)) (.var "n")]
  priority := 5441
  description := "Rubi 5.3.1 cell 6 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#6", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

abbrev Section05_03_01.arctangentExpression := Expr.app1 .arctan

/-- Rubi 5.3.1 cell 1 from the 4.17.3.0 release. -/
def rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction : CalculusRule where
  id := "integration.rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "p")) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.or (.ne (.var "n") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.var "c") (.int 2))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2)))]
  priority := 5436
  description := "Rubi 5.3.1 cell 1 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#1", license := some "MIT"}]}

/-- The heads `rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction.heads : List HeadSemantics := []

/-- Rubi 5.3.1 cell 2 from the 4.17.3.0 release. -/
def rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction : CalculusRule where
  id := "integration.rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "p")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.or (.ne (.var "n") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.var "c") (.int (-2)))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))) (.int 2)))]
  priority := 5437
  description := "Rubi 5.3.1 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#2", license := some "MIT"}]}

/-- The heads `rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.1 #5 -/
def rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewriting : CalculusRule where
  id := "integration.rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1)))) (.int (-1)))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 15627
  description := "RUBI 5.3.1 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:5" "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#5"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 5.3.1 #7 -/
def rubi05_03_01Rule009PowerOfLinearInArctanOfXPowerUnevaluated : CalculusRule where
  id := "integration.rubi05_03_01Rule009PowerOfLinearInArctanOfXPowerUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 206125
  description := "RUBI 5.3.1 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:7" "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#7"

/-- RUBI 5.3.1 #8 -/
def rubi05_03_01Rule010PowerOfLinearInArccotOfXPowerUnevaluated : CalculusRule where
  id := "integration.rubi05_03_01Rule010PowerOfLinearInArccotOfXPowerUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 206126
  description := "RUBI 5.3.1 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:8" "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#8"

end

end OSR.Rubi
