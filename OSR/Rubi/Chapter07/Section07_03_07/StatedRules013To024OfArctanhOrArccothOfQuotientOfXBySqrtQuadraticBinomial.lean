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

/-- Rubi 7.3.7, release cell 14. -/
def rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:14"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "c") (.var "x")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (.var "x") (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "c") (.var "x")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))) (Toolkit.productExpression (.int (-1)) (Toolkit.productExpression (.var "c") (.var "I1"))))
  integrals := [("I1",(Toolkit.productExpression (.var "x") (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2))]
  priority := 6863
  description := "Rubi 7.3.7 cell 14 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#14", license := some "MIT"}]}

/-- The heads `rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction` uses. -/
noncomputable def rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

/-- Rubi 7.3.7, release cell 22. -/
def rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:22"
  x := "x"
  shape := .antideriv
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "c") (.var "x")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.powerExpression (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "c") (.var "x")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (Toolkit.sumExpression (.var "m") (.int (1))))) (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (Toolkit.sumExpression (.var "m") (.int (1)))) (.int (-1))))
  integrals := []
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (.var "b") (Toolkit.powerExpression (.var "c") (.int (2))), .ne (.var "m") (.int (-1)),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 6871
  description := "Rubi 7.3.7 cell 22 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#22", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

/-- Rubi 7.3.7, release cell 20. -/
def rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:20"
  x := "x"
  shape := .antideriv
  body := (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "c") (.var "x")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))) (.int (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.powerExpression (.var "c") (.int (-1)))) (Toolkit.logarithmExpression (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "c") (.var "x")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1))))))
  integrals := []
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (Toolkit.powerExpression (.var "c") (.int (2))),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 6869
  description := "Rubi 7.3.7 cell 20 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#20", license := some "MIT"}]}

/-- The heads `rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm` uses. -/
noncomputable def rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.heads : List HeadSemantics := []

/-- Rubi 7.3.7, release cell 24. -/
def rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:24"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "c") (.var "x")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "d") (Toolkit.productExpression (.var "e") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.hyperbolicArctangentExpression (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (.var "c") (.var "x")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))) (.int (-1)))) (.var "m")) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (Toolkit.powerExpression (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.var "b") (Toolkit.powerExpression (.var "c") (.int (2))), .eq (Toolkit.sumExpression (Toolkit.productExpression (.var "b") (.var "d")) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "a")) (.var "e"))) (.int (0))]
  priority := 6873
  description := "Rubi 7.3.7 cell 24 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#24", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:17"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int (2))), .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "m"]
  priority := 6866
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#17", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus Filter Topology

def rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:19"
  shape := .antideriv; x := "x"
  body := Toolkit.productExpression (.int 1) (Toolkit.reciprocalExpression (Toolkit.productExpression Toolkit.sqrtOfAPlusBTimesXSquared Toolkit.arctanhOfCxOverSqrtOfAPlusBTimesXSquared))
  result := Toolkit.productExpression (Toolkit.productExpression (.int 1) (Toolkit.reciprocalExpression (Toolkit.variableExpression "c"))) (.app1 .ln Toolkit.arctanhOfCxOverSqrtOfAPlusBTimesXSquared)
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  priority := 73130
  description := "RUBI 7.3.7 #19: logarithm of inverse hyperbolic tangent"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:19", revision := some "be375cfd62c2ef990b0207f863123d1f83e8e929", license := some "MIT" },
    { name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#19", revision := some "61e9c18ea248061cd83c67882f7c91a73cef912d", license := some "MIT" }] }

/-- The heads `rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm` uses. -/
noncomputable def rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #15 -/
def rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCopyFrom07_03_04 : CalculusRule where
  id := "integration.rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCopyFrom07_03_04"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2))]
  offCutComplex := [(.var "x")]
  priority := 10103
  description := "RUBI 7.3.4 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:15" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#15"

/-- The heads `rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCopyFrom07_03_04` uses. -/
noncomputable def rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReductionCopyFrom07_03_04.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #17 -/
def rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04 : CalculusRule where
  id := "integration.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 10104
  description := "RUBI 7.3.4 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:17" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#17"

/-- RUBI 7.3.4 #21 -/
def rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04 : CalculusRule where
  id := "integration.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 10105
  description := "RUBI 7.3.4 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:21" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#21"

/-- RUBI 7.3.7 #15 -/
def rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2))]
  offCutComplex := [(.var "x")]
  priority := 10135
  description := "RUBI 7.3.7 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:15" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#15"

/-- The heads `rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction` uses. -/
noncomputable def rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.7 #17 -/
def rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy : CalculusRule where
  id := "integration.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 10201
  description := "RUBI 7.3.7 #17"
  provenance := Section07_03_07.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:17" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#17"

/-- RUBI 7.3.7 #21 -/
def rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 10202
  description := "RUBI 7.3.7 #21"
  provenance := Section07_03_07.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:21" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#21"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #13 -/
def rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04 : CalculusRule where
  id := "integration.rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:13"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2))]
  priority := 11101
  description := "RUBI 7.3.4 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:13" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#13"

/-- The heads `rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04` uses. -/
noncomputable def rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04.heads : List HeadSemantics := []

/-- RUBI 7.3.7 #13 -/
def rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:13"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2))]
  priority := 11102
  description := "RUBI 7.3.7 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:13" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#13"

/-- The heads `rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction` uses. -/
noncomputable def rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.4 #23 -/
def rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04 : CalculusRule where
  id := "integration.rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0)]
  priority := 11836
  description := "RUBI 7.3.4 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:23" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#23"

/-- RUBI 7.3.7 #23 -/
def rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0)]
  priority := 11837
  description := "RUBI 7.3.7 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:23" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#23"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.3.4 #16 -/
def rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctanh (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .arctanh (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))) (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2))]
  offCutComplex := [(.var "x")]
  priority := 207640
  description := "RUBI 7.3.4 #16"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:16" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#16"

/-- The heads `rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReduction` uses. -/
noncomputable def rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.heads : List HeadSemantics := []

/-- RUBI 7.3.4 #18 -/
def rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctanh (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["d", "m", "c", "a", "b"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1))]
  priority := 207642
  description := "RUBI 7.3.4 #18"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:18" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#18"

end

end OSR.Rubi
