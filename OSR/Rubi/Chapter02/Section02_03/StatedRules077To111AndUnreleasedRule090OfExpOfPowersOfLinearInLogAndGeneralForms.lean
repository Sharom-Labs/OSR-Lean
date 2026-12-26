module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi02_03Rule098ExpOfLinearPowerClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule098ExpOfLinearPowerClosedForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:98"
  x := "x"
  shape := .antideriv
  body := Toolkit.exponentialOfDTimesPowerMOfCTimesLinearPowerN
  result := Toolkit.productExpression (Toolkit.productExpression Toolkit.linearAPlusBTimesX Toolkit.exponentialOfDTimesPowerMOfCTimesLinearPowerN) (.pow Toolkit.nestedExponentialDerivativeDenominator (.int (-1)))
  conditions := [.eq (Toolkit.productExpression (Toolkit.variableExpression "m") (Toolkit.variableExpression "n")) (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F","a","b","c","d","m","n"]
  priority := 2778
  description := "Integrate an exponential whose two nested powers have reciprocal exponents."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#98", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting : CalculusRule where
  id := "integration.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:83"
  x := "x"
  shape := .antiderivRec
  body := Toolkit.uTimesExponentialOfAVPlusLogarithmTerm
  result := Toolkit.variableExpression "I1"
  integrals := [("I1",Toolkit.uTimesExponentialTimesPowerOfZ)]
  independent := ["F","a","b","u","v","z"]
  conditions := [.ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 2764
  description := "Split an exponential whose exponent contains a logarithm."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4",locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#83",license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi02_03Rule095LogOfBinomialInExpReduction : CalculusRule where
  id := "integration.rubi02_03Rule095LogOfBinomialInExpReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:95"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.var "n")) (.app1 .ln (.var "F"))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))) (.int (-1)))))]
  conditions := [.ge (.int (0)) (.var "a"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "e", "n"]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))))]
  priority := 2776
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#95", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi02_03Rule095LogOfBinomialInExpReduction` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule095LogOfBinomialInExpReduction.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 2.3 #62 -/
def rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting : CalculusRule where
  id := "integration.rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["F", "g", "d", "e", "n", "a", "b", "c"]
  priority := 203385
  description := "RUBI 2.3 #62"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:62" "2 Exponentials/2.3 Miscellaneous exponentials.m#62"

/-- RUBI 2.3 #63 -/
def rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["F", "g", "d", "e", "n", "a", "c"]
  priority := 203386
  description := "RUBI 2.3 #63"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:63" "2 Exponentials/2.3 Miscellaneous exponentials.m#63"

/-- RUBI 2.3 #67 -/
def rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction : CalculusRule where
  id := "integration.rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app1 .exp (.var "x")) (.pow (.var "x") (.var "m"))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app1 .exp (.var "x")) (.pow (.var "x") (.var "m"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "n") (.int 1)) (.int (-1)))) (.var "I1")) (.app2 .mul (.var "m") (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.app1 .exp (.var "x")) (.pow (.var "x") (.var "m"))) (.app2 .add (.var "n") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app1 .exp (.var "x")) (.pow (.var "x") (.var "m"))) (.var "n"))))]
  independent := ["m", "n"]
  conditions := [.rat (.var "m"),
    .rat (.var "n"),
    .gt (.var "m") (.int 0),
    .gt (.int 0) (.var "n"),
    .ne (.var "n") (.int (-1))]
  priority := 203390
  description := "RUBI 2.3 #67"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:67" "2 Exponentials/2.3 Miscellaneous exponentials.m#67"

/-- RUBI 2.3 #69 -/
def rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:69"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.var "F") (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app1 .ln (.var "F"))) (.app2 .mul (.var "x") (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app1 .ln (.var "F"))) (.pow (.var "x") (.int 2))))))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))]
  independent := ["F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .defined (.app1 .ln (.var "F"))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203392
  description := "RUBI 2.3 #69"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:69" "2 Exponentials/2.3 Miscellaneous exponentials.m#69"

/-- The heads `rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule084ExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 2.3 #70 -/
def rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:70"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "h") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app1 .ln (.var "F"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.var "x")) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app1 .ln (.var "F"))) (.pow (.var "x") (.int 2))))))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))]
  independent := ["g", "h", "m", "F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "n") (.int 0),
    .defined (.app1 .ln (.var "F"))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203393
  description := "RUBI 2.3 #70"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:70" "2 Exponentials/2.3 Miscellaneous exponentials.m#70"

/-- The heads `rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 2.3 #71 -/
def rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi02_03Rule086LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:71"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int 2)))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.app2 .mul (.var "h") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["g", "h", "m", "F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203394
  description := "RUBI 2.3 #71"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:71" "2 Exponentials/2.3 Miscellaneous exponentials.m#71"

/-- RUBI 2.3 #72 -/
def rubi02_03Rule087LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerUnevaluated : CalculusRule where
  id := "integration.rubi02_03Rule087LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerUnevaluated"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:72"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2))))))))]
  independent := ["g", "h", "m", "F", "f", "a", "b", "c", "d", "e", "n"]
  priority := 203395
  description := "RUBI 2.3 #72"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:72" "2 Exponentials/2.3 Miscellaneous exponentials.m#72"

/-- RUBI 2.3 #73 -/
def rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting : CalculusRule where
  id := "integration.rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:73"
  shape := .antiderivRec; x := "x"
  body := (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2))))
  result := (.app2 .mul (.pow (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F")))) (.pow (.var "F") (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))]
  independent := ["F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.int (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F"))),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203396
  description := "RUBI 2.3 #73"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:73" "2 Exponentials/2.3 Miscellaneous exponentials.m#73"

/-- The heads `rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 2.3 #75 -/
def rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting : CalculusRule where
  id := "integration.rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:75"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "h") (.var "m")) (.pow (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F"))))) (.pow (.pow (.var "e") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F"))))) (.pow (.var "F") (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))]
  independent := ["g", "h", "m", "F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.int 0),
    .int (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F"))),
    .or (.int (.var "m")) (.gt (.app2 .mul (.var "h") (.pow (.var "e") (.int (-1)))) (.int 0)),
    .defined (.pow (.var "h") (.var "m")),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203398
  description := "RUBI 2.3 #75"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:75" "2 Exponentials/2.3 Miscellaneous exponentials.m#75"

/-- The heads `rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 2.3 #77 -/
def rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi02_03Rule092LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerSubstitution"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:77"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.app2 .mul (.var "h") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["g", "h", "m", "F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203400
  description := "RUBI 2.3 #77"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:77" "2 Exponentials/2.3 Miscellaneous exponentials.m#77"

/-- RUBI 2.3 #78 -/
def rubi02_03Rule093LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerUnevaluated : CalculusRule where
  id := "integration.rubi02_03Rule093LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerUnevaluated"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:78"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2))))))]
  independent := ["g", "h", "m", "F", "f", "a", "b", "c", "d", "e", "n"]
  priority := 203401
  description := "RUBI 2.3 #78"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:78" "2 Exponentials/2.3 Miscellaneous exponentials.m#78"

/-- RUBI 2.3 #79 -/
def rubi02_03Rule094LogOfBinomialInExpSubstitution : CalculusRule where
  id := "integration.rubi02_03Rule094LogOfBinomialInExpSubstitution"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:79"
  shape := .antiderivSubst; x := "x"
  body := (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")))]
  independent := ["a", "b", "F", "e", "c", "d", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203402
  description := "RUBI 2.3 #79"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:79" "2 Exponentials/2.3 Miscellaneous exponentials.m#79"

/-- RUBI 2.3 #81 -/
def rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewriting : CalculusRule where
  id := "integration.rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:81"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.var "v"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.var "v"))) (.var "n")) (.pow (.pow (.var "F") (.app2 .mul (.var "n") (.var "v"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "n") (.var "v")))))]
  independent := ["u", "a", "F", "v", "n"]
  conditions := [.nint (.var "n"),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203404
  description := "RUBI 2.3 #81"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:81" "2 Exponentials/2.3 Miscellaneous exponentials.m#81"

/-- RUBI 2.3 #86 -/
def rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution : CalculusRule where
  id := "integration.rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:86"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.pow (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "F", "c", "d", "e", "f", "g", "n", "A", "B", "C"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))))) (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)]
  priority := 203415
  description := "RUBI 2.3 #86"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:86" "2 Exponentials/2.3 Miscellaneous exponentials.m#86"

/-- RUBI 2.3 #87 -/
def rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution : CalculusRule where
  id := "integration.rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:87"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.pow (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "F", "c", "d", "e", "f", "g", "n", "A", "C"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)]
  priority := 203416
  description := "RUBI 2.3 #87"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:87" "2 Exponentials/2.3 Miscellaneous exponentials.m#87"

/-- RUBI 2.3 #88 -/
def rubi02_03Rule110PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi02_03Rule110PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:88"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "F", "c", "d", "e", "f", "g", "n", "A", "B", "C"]
  conditions := []
  priority := 203417
  description := "RUBI 2.3 #88"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:88" "2 Exponentials/2.3 Miscellaneous exponentials.m#88"

/-- RUBI 2.3 #89 -/
def rubi02_03Rule111PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated : CalculusRule where
  id := "integration.rubi02_03Rule111PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:89"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "F", "c", "d", "e", "f", "g", "n", "A", "C"]
  conditions := []
  priority := 203418
  description := "RUBI 2.3 #89"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:89" "2 Exponentials/2.3 Miscellaneous exponentials.m#89"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 2.3 #82 -/
def rubi02_03Rule101FunctionTimesExpPowerRewriting : CalculusRule where
  id := "integration.rubi02_03Rule101FunctionTimesExpPowerRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:82"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.int (-1)) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n"))))]
  independent := ["u", "a", "F", "v0", "v1", "b", "w0", "w1", "n"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "v1") (.int 0),
    .ne (.var "w1") (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203408
  description := "RUBI 2.3 #82"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:82" "2 Exponentials/2.3 Miscellaneous exponentials.m#82"

/-- RUBI 2.3 #83 -/
def rubi02_03Rule102FunctionTimesExpPowerRewriting : CalculusRule where
  id := "integration.rubi02_03Rule102FunctionTimesExpPowerRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:83"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "G") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n"))))]
  independent := ["u", "a", "F", "v0", "v1", "b", "G", "w0", "w1", "n"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "v1") (.int 0),
    .ne (.var "w1") (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1),
    .ne (.var "G") (.int 1)]
  priority := 203409
  description := "RUBI 2.3 #83"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:83" "2 Exponentials/2.3 Miscellaneous exponentials.m#83"

/-- RUBI 2.3 #90 -/
def rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm : CalculusRule where
  id := "integration.rubi02_03UnreleasedRule090LinearPowerTimesExpTimesLinearClosedForm"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:90"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "w1") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "v1") (.var "c")) (.var "u1")) (.app1 .ln (.var "F"))) (.int (-1))))
  independent := ["u0", "u1", "m", "F", "c", "v0", "v1", "w0", "w1"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "w1") (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "u1") (.var "w1")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "v1")) (.var "c")) (.app2 .add (.app2 .mul (.var "u1") (.var "w0")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "u0")) (.var "w1")))) (.app1 .ln (.var "F")))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203429
  description := "RUBI 2.3 #90"
  provenance := migratedListProvenance "rubi:2 Exponentials/2.3 Miscellaneous exponentials:90" "2 Exponentials/2.3 Miscellaneous exponentials.m#90"

end

end OSR.Rubi
