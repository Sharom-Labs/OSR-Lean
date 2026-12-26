module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter07.Section07_03_07.Lemmas.Provenance
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

abbrev Section07_03_07.hyperbolicArctangentExpression := Expr.app1 .arctanh

abbrev Section07_03_07.tangentExpression := Expr.app1 .tan

abbrev Section07_03_07.cotangentExpression := Expr.app1 .cot

abbrev Section07_03_07.secantExpression := Expr.app1 .sec

/-- Rubi 7.3.7, release cell 44. -/
def rubi07_03_07Rule044ArccothOfTanReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule044ArccothOfTanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:44"
  x := "x"
  shape := .antiderivRec
  body := (Section07_03_07.hyperbolicArctangentExpression (Toolkit.powerExpression (Section07_03_07.tangentExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x")))) (.int (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (.var "x") (Section07_03_07.hyperbolicArctangentExpression (Toolkit.powerExpression (Section07_03_07.tangentExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x")))) (.int (-1))))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (.var "b") (.var "I1"))))
  integrals := [("I1",(Toolkit.productExpression (.var "x") (Section07_03_07.secantExpression (Toolkit.sumExpression (Toolkit.productExpression (.int (2)) (.var "a")) (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  conditions := []
  priority := 6893
  description := "Rubi 7.3.7 cell 44 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#44", license := some "MIT"}]}

/-- The heads `rubi07_03_07Rule044ArccothOfTanReduction` uses. -/
noncomputable def rubi07_03_07Rule044ArccothOfTanReduction.heads : List HeadSemantics := []

/-- Rubi 7.3.7, release cell 46. -/
def rubi07_03_07Rule046ArccothOfCotReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule046ArccothOfCotReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:46"
  x := "x"
  shape := .antiderivRec
  body := (Section07_03_07.hyperbolicArctangentExpression (Toolkit.powerExpression (Section07_03_07.cotangentExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x")))) (.int (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (.var "x") (Section07_03_07.hyperbolicArctangentExpression (Toolkit.powerExpression (Section07_03_07.cotangentExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x")))) (.int (-1))))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (.var "b") (.var "I1"))))
  integrals := [("I1",(Toolkit.productExpression (.var "x") (Section07_03_07.secantExpression (Toolkit.sumExpression (Toolkit.productExpression (.int (2)) (.var "a")) (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  conditions := []
  priority := 6895
  description := "Rubi 7.3.7 cell 46 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#46", license := some "MIT"}]}

/-- The heads `rubi07_03_07Rule046ArccothOfCotReduction` uses. -/
noncomputable def rubi07_03_07Rule046ArccothOfCotReduction.heads : List HeadSemantics := []

/-- Rubi 7.3.7, release cell 48. -/
def rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:48"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "e") (Toolkit.productExpression (.var "f") (.var "x"))) (.var "m")) (Section07_03_07.hyperbolicArctangentExpression (Toolkit.powerExpression (Section07_03_07.tangentExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x")))) (.int (-1)))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "e") (Toolkit.productExpression (.var "f") (.var "x"))) (Toolkit.sumExpression (.var "m") (.int (1)))) (Section07_03_07.hyperbolicArctangentExpression (Toolkit.powerExpression (Section07_03_07.tangentExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x")))) (.int (-1))))) (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (Toolkit.sumExpression (.var "m") (.int (1)))) (.int (-1)))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (Toolkit.sumExpression (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "e") (Toolkit.productExpression (.var "f") (.var "x"))) (Toolkit.sumExpression (.var "m") (.int (1)))) (Section07_03_07.secantExpression (Toolkit.sumExpression (Toolkit.productExpression (.int (2)) (.var "a")) (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 6897
  description := "Rubi 7.3.7 cell 48 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#48", license := some "MIT"}]}

/-- The heads `rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction` uses. -/
noncomputable def rubi07_03_07Rule048LinearPowerTimesArccothOfTanReduction.heads : List HeadSemantics := []

/-- Rubi 7.3.7, release cell 50. -/
def rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:50"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "e") (Toolkit.productExpression (.var "f") (.var "x"))) (.var "m")) (Section07_03_07.hyperbolicArctangentExpression (Toolkit.powerExpression (Section07_03_07.cotangentExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x")))) (.int (-1)))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "e") (Toolkit.productExpression (.var "f") (.var "x"))) (Toolkit.sumExpression (.var "m") (.int (1)))) (Section07_03_07.hyperbolicArctangentExpression (Toolkit.powerExpression (Section07_03_07.cotangentExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x")))) (.int (-1))))) (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (Toolkit.sumExpression (.var "m") (.int (1)))) (.int (-1)))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (Toolkit.productExpression (.var "f") (Toolkit.sumExpression (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "e") (Toolkit.productExpression (.var "f") (.var "x"))) (Toolkit.sumExpression (.var "m") (.int (1)))) (Section07_03_07.secantExpression (Toolkit.sumExpression (Toolkit.productExpression (.int (2)) (.var "a")) (Toolkit.productExpression (Toolkit.productExpression (.int (2)) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 6899
  description := "Rubi 7.3.7 cell 50 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#50", license := some "MIT"}]}

/-- The heads `rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction` uses. -/
noncomputable def rubi07_03_07Rule050LinearPowerTimesArccothOfCotReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:47"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app1 .sec (.app2 .add (.app2 .mul (.int (2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "x"))))))]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)]
  independent := ["a", "b", "e", "f", "m"]
  priority := 6896
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#47", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction` uses. -/
noncomputable def rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction.heads : List HeadSemantics := []

end

section
open Calculus

/-- RUBI 7.3.7, Toolkit.Statements.Helpers.integrationBounds_source rule 47 (OSR legacy ID). -/
def rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:47"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))) (Toolkit.variableExpression "m")) (.app1 .arctanh (.app1 .cot (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression
    (Toolkit.variableExpression "b") (Toolkit.variableExpression "x"))))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))) (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1))) (.app1 .arctanh
    (.app1 .cot (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "x")))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1))) (Toolkit.integerExpression (-1)))) (Toolkit.productExpression
    (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "b")) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1))) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))) (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1))) (.app1
    .sec (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 106746
  description := "RUBI 7.3.7, source rule 47 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromIntegrationRulesRevisionAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:47"
    "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#47" "4.16.1"

/-- The heads `rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction` uses. -/
noncomputable def rubi07_03_07Rule049LinearPowerTimesArctanhOfCotReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #45 -/
def rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04 : CalculusRule where
  id := "integration.rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sec (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 10106
  description := "RUBI 7.3.4 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:45" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#45"

/-- The heads `rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04` uses. -/
noncomputable def rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionCopyFrom07_03_04.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.7 #45 -/
def rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy : CalculusRule where
  id := "integration.rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sec (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 10203
  description := "RUBI 7.3.7 #45"
  provenance := Section07_03_07.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:45" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#45"

/-- The heads `rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy` uses. -/
noncomputable def rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReductionListCopy.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #41 -/
def rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04 : CalculusRule where
  id := "integration.rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:41"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.app1 .sec (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  priority := 11874
  description := "RUBI 7.3.4 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:41" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#41"

/-- The heads `rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04` uses. -/
noncomputable def rubi07_03_07Rule043ArctanhOfTanReductionCopyFrom07_03_04.heads : List HeadSemantics := []

/-- RUBI 7.3.7 #41 -/
def rubi07_03_07Rule043ArctanhOfTanReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule043ArctanhOfTanReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:41"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.app1 .sec (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x"))))))]
  independent := ["a", "b"]
  priority := 11875
  description := "RUBI 7.3.7 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:41" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#41"

/-- The heads `rubi07_03_07Rule043ArctanhOfTanReduction` uses. -/
noncomputable def rubi07_03_07Rule043ArctanhOfTanReduction.heads : List HeadSemantics := []

end

section
open Calculus

/-- RUBI 7.3.7, Toolkit.Statements.Helpers.integrationRecovered_source rule 43 (OSR legacy ID). -/
def rubi07_03_07Rule045ArctanhOfCotReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule045ArctanhOfCotReduction"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:43"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .arctanh (.app1 .cot (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "x")))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "x") (.app1 .arctanh (.app1 .cot (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "x")))))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression
    (-1)) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.variableExpression "x") (.app1 .sec (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "b")) (Toolkit.variableExpression
    "x"))))))]
  independent := ["a", "b"]
  priority := 106742
  description := "RUBI 7.3.7, source rule 43 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:43"
    "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#43" "4.16.1"

/-- The heads `rubi07_03_07Rule045ArctanhOfCotReduction` uses. -/
noncomputable def rubi07_03_07Rule045ArctanhOfCotReduction.heads : List HeadSemantics := []

end

end OSR.Rubi
