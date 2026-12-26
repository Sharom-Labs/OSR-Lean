module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter07.Section07_03_07.Lemmas.Provenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Rubi 7.3.7, release cell 4. -/
def rubi07_03_07Rule004ArccothOfBinomialOverXExpansion : CalculusRule where
  id := "integration.rubi07_03_07Rule004ArccothOfBinomialOverXExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:4"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.var "n")))) (.int (-1)))) (Toolkit.powerExpression (.var "x") (.int (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.int (2)) (.int (-1)))) (.var "I1")) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (.int (2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.logarithmExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.var "n")))) (.int (-1)))))) (Toolkit.powerExpression (.var "x") (.int (-1))))), ("I2",(Toolkit.productExpression (Toolkit.logarithmExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.int (1))) (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.var "n")))) (.int (-1)))))) (Toolkit.powerExpression (.var "x") (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := []
  priority := 6853
  description := "Rubi 7.3.7 cell 4 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

/-- Rubi 7.3.7, release cell 2. -/
def rubi07_03_07Rule002ArccothOfBinomialReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule002ArccothOfBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:2"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.var "n")))) (.int (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (.var "x") (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.var "n")))) (.int (-1))))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (Toolkit.productExpression (.var "b") (.var "n")) (.var "I1"))))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (.var "x") (.var "n")) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (.int (-1)) (Toolkit.powerExpression (.var "a") (.int (2))))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.int (2))) (.var "a")) (.var "b")) (Toolkit.powerExpression (.var "x") (.var "n")))) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.powerExpression (.var "b") (.int (2)))) (Toolkit.powerExpression (.var "x") (Toolkit.productExpression (.int (2)) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := []
  priority := 6851
  description := "Rubi 7.3.7 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#2", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting : CalculusRule where
  id := "integration.rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arctanh (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1))))) (.int (-1)))) (.var "m"))))]
  conditions := [.ne (.var "u") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "m") (.int 0)]
  independent := ["a", "b", "c", "m", "n", "u"]
  priority := 6860
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting : CalculusRule where
  id := "integration.rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.int (-1)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .arctanh (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1)))))) (.var "m"))))]
  conditions := []
  independent := ["a", "b", "c", "m", "n", "u"]
  priority := 6861
  description := "Normalize the reciprocal argument of the inverse function inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #1 -/
def rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04 : CalculusRule where
  id := "integration.rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:1"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  priority := 10701
  description := "RUBI 7.3.4 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#1"

/-- RUBI 7.3.7 #1 -/
def rubi07_03_07Rule001ArctanhOfBinomialReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule001ArctanhOfBinomialReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:1"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  priority := 10702
  description := "RUBI 7.3.7 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.7 #3 -/
def rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion : CalculusRule where
  id := "integration.rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "n"]
  priority := 11505
  description := "RUBI 7.3.7 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:3" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#3"

/-- RUBI 7.3.4 #3 -/
def rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04 : CalculusRule where
  id := "integration.rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "n"]
  priority := 11506
  description := "RUBI 7.3.4 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:3" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#3"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #7 -/
def rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04 : CalculusRule where
  id := "integration.rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:7"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))),
    ("I2", (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "f"]
  priority := 11831
  description := "RUBI 7.3.4 #7"
  provenance := Section07_03_07.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:7" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#7"

/-- RUBI 7.3.4 #9 -/
def rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04 : CalculusRule where
  id := "integration.rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))))]
  independent := ["a", "b", "c", "d", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0)]
  priority := 11832
  description := "RUBI 7.3.4 #9"
  provenance := Section07_03_07.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:9" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#9"

/-- RUBI 7.3.7 #7 -/
def rubi07_03_07Rule007ArctanhOfLinearInExpExpansion : CalculusRule where
  id := "integration.rubi07_03_07Rule007ArctanhOfLinearInExpExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:7"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))),
    ("I2", (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "f"]
  priority := 11833
  description := "RUBI 7.3.7 #7"
  provenance := Section07_03_07.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:7" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#7"

/-- RUBI 7.3.7 #9 -/
def rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion : CalculusRule where
  id := "integration.rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))))]
  independent := ["a", "b", "c", "d", "f", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0)]
  priority := 11834
  description := "RUBI 7.3.7 #9"
  provenance := Section07_03_07.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:9" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#9"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.3.4 #5 -/
def rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n"]
  conditions := [.rat (.var "m"),
    .rat (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .add (.var "m") (.int 1)) (.var "n")]
  priority := 207629
  description := "RUBI 7.3.4 #5"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:5" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#5"

/-- RUBI 7.3.4 #6 -/
def rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n"]
  conditions := [.rat (.var "m"),
    .rat (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .add (.var "m") (.int 1)) (.var "n")]
  priority := 207630
  description := "RUBI 7.3.4 #6"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:6" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#6"

/-- RUBI 7.3.4 #8 -/
def rubi07_03_07Rule008ArccothOfLinearInExpExpansion : CalculusRule where
  id := "integration.rubi07_03_07Rule008ArccothOfLinearInExpExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:8"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))))),
    ("I2", (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))))]
  independent := ["a", "b", "f", "c", "d"]
  priority := 207632
  description := "RUBI 7.3.4 #8"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:8" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#8"

/-- The heads `rubi07_03_07Rule008ArccothOfLinearInExpExpansion` uses. -/
noncomputable def rubi07_03_07Rule008ArccothOfLinearInExpExpansion.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #10 -/
def rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion : CalculusRule where
  id := "integration.rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))))))]
  independent := ["m", "a", "b", "f", "c", "d"]
  conditions := []
  priority := 207634
  description := "RUBI 7.3.4 #10"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:10" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#10"

/-- The heads `rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion` uses. -/
noncomputable def rubi07_03_07Rule010XPowerTimesArccothOfLinearInExpExpansion.heads : List HeadSemantics := []

end

end OSR.Rubi
