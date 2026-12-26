module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

abbrev Section07_03_07.exponentialExpression := Expr.app1 .exp

abbrev Section07_03_07.hyperbolicTangentExpression := Expr.app1 .tanh

abbrev Section07_03_07.hyperbolicCotangentExpression := Expr.app1 .coth

/-- Rubi 7.3.7, release cell 28. -/
def rubi07_03_07Rule028ArccothOfLinearInTanhReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule028ArccothOfLinearInTanhReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:28"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.var "d") (Section07_03_07.hyperbolicTangentExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x")))))) (.int (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (.var "x") (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.var "d") (Section07_03_07.hyperbolicTangentExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x")))))) (.int (-1))))) (Toolkit.productExpression (.var "b") (.var "I1")))
  integrals := [("I1",(Toolkit.productExpression (.var "x") (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.int (-1)) (.var "d"))) (Toolkit.productExpression (.var "c") (Section07_03_07.exponentialExpression (Toolkit.sumExpression (Toolkit.productExpression (.int (2)) (.var "a")) (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1)]
  priority := 6877
  description := "Rubi 7.3.7 cell 28 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#28", license := some "MIT"}]}

/-- The heads `rubi07_03_07Rule028ArccothOfLinearInTanhReduction` uses. -/
noncomputable def rubi07_03_07Rule028ArccothOfLinearInTanhReduction.heads : List HeadSemantics := []

/-- Rubi 7.3.7, release cell 30. -/
def rubi07_03_07Rule030ArccothOfLinearInCothReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule030ArccothOfLinearInCothReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:30"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.var "d") (Section07_03_07.hyperbolicCotangentExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x")))))) (.int (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (.var "x") (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.var "d") (Section07_03_07.hyperbolicCotangentExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x")))))) (.int (-1))))) (Toolkit.productExpression (.var "b") (.var "I1")))
  integrals := [("I1",(Toolkit.productExpression (.var "x") (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.int (-1)) (.var "d"))) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "c")) (Section07_03_07.exponentialExpression (Toolkit.sumExpression (Toolkit.productExpression (.int (2)) (.var "a")) (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1)]
  priority := 6879
  description := "Rubi 7.3.7 cell 30 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#30", license := some "MIT"}]}

/-- The heads `rubi07_03_07Rule030ArccothOfLinearInCothReduction` uses. -/
noncomputable def rubi07_03_07Rule030ArccothOfLinearInCothReduction.heads : List HeadSemantics := []

end

section
open Calculus

/-- RUBI 7.3.7, Toolkit.Statements.Helpers.integrationRecovered_source rule 25 (OSR legacy ID). -/
def rubi07_03_07Rule027ArctanhOfLinearInTanhReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule027ArctanhOfLinearInTanhReduction"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:25"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .arctanh (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .tanh (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "x")))))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "x") (.app1 .arctanh (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .tanh (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b")
    (Toolkit.variableExpression "x")))))))) (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.variableExpression "x") (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d"))) (Toolkit.productExpression (Toolkit.variableExpression "c")
    (.app1 .exp (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1)]
  priority := 106724
  description := "RUBI 7.3.7, source rule 25 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:25"
    "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#25" "4.16.1"

/-- The heads `rubi07_03_07Rule027ArctanhOfLinearInTanhReduction` uses. -/
noncomputable def rubi07_03_07Rule027ArctanhOfLinearInTanhReduction.heads : List HeadSemantics := []

/-- RUBI 7.3.7, Toolkit.Statements.Helpers.integrationRecovered_source rule 27 (OSR legacy ID). -/
def rubi07_03_07Rule029ArctanhOfLinearInCothReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule029ArctanhOfLinearInCothReduction"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:27"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .arctanh (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .coth (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "x")))))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "x") (.app1 .arctanh (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .coth (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b")
    (Toolkit.variableExpression "x")))))))) (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.variableExpression "x") (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d"))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression
    (-1)) (Toolkit.variableExpression "c")) (.app1 .exp (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 2)) (.int 1)]
  priority := 106726
  description := "RUBI 7.3.7, source rule 27 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:27"
    "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#27" "4.16.1"

/-- The heads `rubi07_03_07Rule029ArctanhOfLinearInCothReduction` uses. -/
noncomputable def rubi07_03_07Rule029ArctanhOfLinearInCothReduction.heads : List HeadSemantics := []

/-- RUBI 7.3.7, Toolkit.Statements.Helpers.integrationRecovered_source rule 29 (OSR legacy ID). -/
def rubi07_03_07Rule031ArctanhOfLinearInTanhReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule031ArctanhOfLinearInTanhReduction"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:29"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .arctanh (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .tanh (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "x")))))))
  result := (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "x") (.app1 .arctanh (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .tanh (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression
    "b") (Toolkit.variableExpression "x")))))))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "c"))) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d")))) (Toolkit.variableExpression
    "osrIntegral1"))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "b")) (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.variableExpression "c")) (Toolkit.variableExpression "d"))) (Toolkit.variableExpression "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "x") (.app1 .exp (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression
    "b")) (Toolkit.variableExpression "x"))))) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "c"))) (Toolkit.variableExpression "d")) (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.productExpression (Toolkit.integerExpression
    (-1)) (Toolkit.variableExpression "c"))) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d"))) (.app1 .exp (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "b")) (Toolkit.variableExpression
    "x")))))) (Toolkit.integerExpression (-1))))), ("osrIntegral2", (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "x") (.app1 .exp (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.productExpression (Toolkit.productExpression
    (Toolkit.integerExpression 2) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "x"))))) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d"))) (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.integerExpression 1)
    (Toolkit.variableExpression "c")) (Toolkit.variableExpression "d")) (.app1 .exp (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := []
  priority := 106728
  description := "RUBI 7.3.7, source rule 29 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:29"
    "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#29" "4.16.1"

/-- The heads `rubi07_03_07Rule031ArctanhOfLinearInTanhReduction` uses. -/
noncomputable def rubi07_03_07Rule031ArctanhOfLinearInTanhReduction.heads : List HeadSemantics := []

/-- RUBI 7.3.7, Toolkit.Statements.Helpers.integrationRecovered_source rule 31 (OSR legacy ID). -/
def rubi07_03_07Rule033ArctanhOfLinearInCothReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule033ArctanhOfLinearInCothReduction"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:31"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .arctanh (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .coth (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "x")))))))
  result := (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "x") (.app1 .arctanh (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .coth (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression
    "b") (Toolkit.variableExpression "x")))))))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.variableExpression "c")) (Toolkit.variableExpression "d"))) (Toolkit.variableExpression "osrIntegral1"))) (Toolkit.productExpression (Toolkit.productExpression
    (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "b")) (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "c"))) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d")))) (Toolkit.variableExpression
    "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "x") (.app1 .exp (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression
    "b")) (Toolkit.variableExpression "x"))))) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d"))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.sumExpression (Toolkit.sumExpression
    (Toolkit.integerExpression 1) (Toolkit.variableExpression "c")) (Toolkit.variableExpression "d"))) (.app1 .exp (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression
    (-1))))), ("osrIntegral2", (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "x") (.app1 .exp (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "b"))
    (Toolkit.variableExpression "x"))))) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "c"))) (Toolkit.variableExpression "d")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.integerExpression 1)
    (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "c"))) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d")))) (.app1 .exp (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression
    "b")) (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := []
  priority := 106730
  description := "RUBI 7.3.7, source rule 31 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:31"
    "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#31" "4.16.1"

/-- The heads `rubi07_03_07Rule033ArctanhOfLinearInCothReduction` uses. -/
noncomputable def rubi07_03_07Rule033ArctanhOfLinearInCothReduction.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.3.4 #30 -/
def rubi07_03_07Rule032ArccothOfLinearInTanhReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule032ArccothOfLinearInTanhReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:30"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d")) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := []
  priority := 207656
  description := "RUBI 7.3.4 #30"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:30" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#30"

/-- The heads `rubi07_03_07Rule032ArccothOfLinearInTanhReduction` uses. -/
noncomputable def rubi07_03_07Rule032ArccothOfLinearInTanhReduction.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #32 -/
def rubi07_03_07Rule034ArccothOfLinearInCothReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule034ArccothOfLinearInCothReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:32"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.int (-1)) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := []
  priority := 207658
  description := "RUBI 7.3.4 #32"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:32" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#32"

/-- The heads `rubi07_03_07Rule034ArccothOfLinearInCothReduction` uses. -/
noncomputable def rubi07_03_07Rule034ArccothOfLinearInCothReduction.heads : List HeadSemantics := []

end

end OSR.Rubi
