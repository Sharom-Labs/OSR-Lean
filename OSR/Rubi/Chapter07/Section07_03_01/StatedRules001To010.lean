module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Rubi 7.3.1, release cell 6. -/
def rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting : CalculusRule where
  id := "integration.rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m:6"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (Toolkit.powerExpression (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",(Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.hyperbolicArctangentExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (Toolkit.productExpression (.int (-1)) (.var "n"))) (Toolkit.powerExpression (.var "c") (.int (-1))))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := []
  priority := 6532
  description := "Rubi 7.3.1 cell 6 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#6", license := some "MIT"}]}

/-- The heads `rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting` uses. -/
noncomputable def rubi07_03_01Rule006PowerOfLinearInArccothOfXPowerRewriting.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus

abbrev Section07_03_01.hyperbolicArctangentExpression := Expr.app1 .arctanh

/-- Rubi 7.3.1, release cell 1. -/
def rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction : CalculusRule where
  id := "integration.rubi07_03_01Rule001PowerOfLinearInArctanhOfXPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m:1"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section07_03_01.hyperbolicArctangentExpression (Toolkit.productExpression (.var "c") (Toolkit.powerExpression (.var "x") (.var "n")))))) (.var "p"))
  result := (Toolkit.sumExpression (Toolkit.productExpression (.var "x") (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section07_03_01.hyperbolicArctangentExpression (Toolkit.productExpression (.var "c") (Toolkit.powerExpression (.var "x") (.var "n")))))) (.var "p"))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.var "b") (.var "c")) (.var "n")) (.var "p")) (.var "I1"))))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (.var "n")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section07_03_01.hyperbolicArctangentExpression (Toolkit.productExpression (.var "c") (Toolkit.powerExpression (.var "x") (.var "n")))))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.int (-1)) (.int (1)))))) (Toolkit.powerExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.powerExpression (.var "c") (.int (2)))) (Toolkit.powerExpression (.var "x") (Toolkit.productExpression (.int (2)) (.var "n"))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .or (.eq (.var "n") (.int (1))) (.eq (.var "p") (.int (1)))]
  priority := 6527
  description := "Rubi 7.3.1 cell 1 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#1", license := some "MIT"}]}

/-- Rubi 7.3.1, release cell 2. -/
def rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction : CalculusRule where
  id := "integration.rubi07_03_01Rule002PowerOfLinearInArccothOfXPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m:2"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section07_03_01.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (Toolkit.powerExpression (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := (Toolkit.sumExpression (Toolkit.productExpression (.var "x") (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section07_03_01.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (Toolkit.powerExpression (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.var "b") (.var "c")) (.var "n")) (.var "p")) (.var "I1"))))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "x") (.var "n")) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Section07_03_01.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (Toolkit.powerExpression (.var "x") (.var "n"))) (.int (-1)))))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.int (-1)) (.int (1)))))) (Toolkit.powerExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.powerExpression (.var "c") (.int (2)))) (Toolkit.powerExpression (.var "x") (Toolkit.productExpression (.int (2)) (.var "n"))))) (.int (-1)))))]
  substs := []
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .or (.eq (.var "n") (.int (1))) (.eq (.var "p") (.int (1)))]
  priority := 6528
  description := "Rubi 7.3.1 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#2", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.1 #5 -/
def rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting : CalculusRule where
  id := "integration.rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1)))) (.int (-1)))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.ne (.var "c") (.int 0)]
  priority := 14224
  description := "RUBI 7.3.1 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:5" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#5"

/-- The heads `rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting` uses. -/
noncomputable def rubi07_03_01Rule005PowerOfLinearInArctanhOfXPowerRewriting.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.3.1 #3 -/
def rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting : CalculusRule where
  id := "integration.rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.var "n")))))) (.pow (.int 2) (.int (-1))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := []
  priority := 207267
  description := "RUBI 7.3.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:3" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#3"

/-- The heads `rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting` uses. -/
noncomputable def rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.1 #4 -/
def rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting : CalculusRule where
  id := "integration.rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1))))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "c") (.int (-1))))))) (.pow (.int 2) (.int (-1))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := []
  priority := 207268
  description := "RUBI 7.3.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:4" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#4"

/-- The heads `rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting` uses. -/
noncomputable def rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.1 #7 -/
def rubi07_03_01Rule009PowerOfLinearInArctanhOfXPowerUnevaluated : CalculusRule where
  id := "integration.rubi07_03_01Rule009PowerOfLinearInArctanhOfXPowerUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 207273
  description := "RUBI 7.3.1 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:7" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#7"

/-- RUBI 7.3.1 #8 -/
def rubi07_03_01Rule010PowerOfLinearInArccothOfXPowerUnevaluated : CalculusRule where
  id := "integration.rubi07_03_01Rule010PowerOfLinearInArccothOfXPowerUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 207274
  description := "RUBI 7.3.1 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p:8" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 (a+b arctanh(c x^n))^p.m#8"

end

end OSR.Rubi
