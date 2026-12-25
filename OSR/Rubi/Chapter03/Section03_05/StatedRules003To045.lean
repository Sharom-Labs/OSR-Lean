module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Toolkit.LinearSplitRules
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

def rubi03_05Rule041ExpOfLogOfFunctionRewriting : CalculusRule where
  id := "integration.rubi03_05Rule041ExpOfLogOfFunctionRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:41"
  x := "x"
  shape := .antiderivRec
  body := Toolkit.variableToThePowerATimesLogarithm "f" "u"
  result := Toolkit.variableExpression "I1"
  integrals := [("I1",Toolkit.variableToThePowerATimesLogarithm "u" "f")]
  independent := ["a","f","u"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 1)]
  priority := 3122
  description := "Exchange the exponential base and the argument of a logarithm."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4",locator := "3 Logarithms/3.5 Miscellaneous logarithms.m#41",license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi03_05Rule003LogOfPowerOfLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi03_05Rule003LogOfPowerOfLogOfXPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:3"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .ln (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.int (1)) (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["c", "d", "n", "p"]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))), (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))]
  priority := 3084
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.5 Miscellaneous logarithms.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi03_05Rule003LogOfPowerOfLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule003LogOfPowerOfLogOfXPowerReduction.heads : List HeadSemantics := []

def rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:5"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  priority := 3086
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.5 Miscellaneous logarithms.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:17"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "f") (.int (2)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (2)))))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2))))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))))]
  independent := ["a", "c", "d", "e", "f"]
  priority := 3098
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.5 Miscellaneous logarithms.m#17", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:19"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "f") (.int (2)))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (2)))))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2))))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))))]
  independent := ["a", "c", "d", "e", "f", "g", "m"]
  priority := 3100
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.5 Miscellaneous logarithms.m#19", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

def rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting : CalculusRule where
  id := "integration.rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:45"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "r"))) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .mul (.var "p") (.var "r")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "r"))))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))))]
  conditions := [.int (.var "p"),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "m", "n", "p", "q", "r", "u"]
  priority := 3125
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.5 Miscellaneous logarithms.m#45", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology

def Section03_05.rubiSourceSection : String := "rubi:3 Logarithms/3.5 Miscellaneous logarithms"

/-- `a + b log(c log(d x^n)^p)`. -/
abbrev Section03_05.aPlusBTimesLogOfCTimesLogPowerP : Expr :=
  Toolkit.sumExpression (variableExpression "a") (Toolkit.productExpression (variableExpression "b") (Toolkit.logarithmExpression (Toolkit.productExpression (variableExpression "c") (.pow logarithmOfDTimesXPowerN (variableExpression "p")))))

/-- `Int[(a + b Log[c Log[d x^n]^p])/x, x] :=
Log[d x^n] (a + b Log[c Log[d x^n]^p])/n - b p Log[x]`. -/
def rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedForm : CalculusRule where
  id := "integration.rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedForm"; legacyId := some s!"{Section03_05.rubiSourceSection}:2"; shape := .antideriv
  x := "x"; body := Toolkit.productExpression Section03_05.aPlusBTimesLogOfCTimesLogPowerP (reciprocalExpression Toolkit.variableX)
  result := Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression logarithmOfDTimesXPowerN Section03_05.aPlusBTimesLogOfCTimesLogPowerP) (reciprocalExpression (variableExpression "n")))
    (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (variableExpression "b")) (variableExpression "p")) (Toolkit.logarithmExpression Toolkit.variableX))
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))), (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "n", "p"]; priority := 40
  description := "Antiderivative of (a + b log(c log(d x^n)^p))/x"
  provenance := provenanceFromIntegrationRulesAndRubi s!"{Section03_05.rubiSourceSection}:2" "3 Logarithms/3.5 Miscellaneous logarithms.m#2"

/-- The heads `rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedForm.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus Filter Topology

def Section03_05.rubiSourceSectionOfReductionRules : String := "rubi:3 Logarithms/3.5 Miscellaneous logarithms"

/-- `log(c log(d x^n)^p)`. -/
abbrev Section03_05.logOfCTimesLogPowerP : Expr := Toolkit.logarithmExpression (Toolkit.productExpression (Toolkit.variableExpression "c") (.pow Toolkit.logarithmOfDTimesXPowerN (Toolkit.variableExpression "p")))

/-- `Int[Log[c Log[d x^n]^p], x] := x Log[c Log[d x^n]^p] - n p Int[1/Log[d x^n], x]`. -/
def rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopy : CalculusRule where
  id := "integration.rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopy"
  legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:1"
  shape := .antiderivRec
  x := "x"
  body := (.app1 .ln (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "p")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["c", "d", "n", "p"]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))), (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))]
  priority := 200
  description := "Integration by parts of log(c log(d x^n)^p)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi s!"{Section03_05.rubiSourceSectionOfReductionRules}:1" "3 Logarithms/3.5 Miscellaneous logarithms.m#1"

/-- The heads `rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopy.heads : List HeadSemantics := []

/-- `Int[(e x)^m (a + b Log[c Log[d x^n]^p]), x]`, by parts, for `m ≠ -1`. -/
def rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopy : CalculusRule where
  id := "integration.rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopy"
  legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:3"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))), (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))]
  priority := 450
  description := "Integration by parts of (e x)^m (a + b log(c log(d x^n)^p))"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi s!"{Section03_05.rubiSourceSectionOfReductionRules}:3" "3 Logarithms/3.5 Miscellaneous logarithms.m#3"

/-- The heads `rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopy.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.5 #10 -/
def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy : CalculusRule where
  id := "integration.rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:10"
  shape := .antiderivRec; x := "x"
  body := (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.pow (.var "f") (.int 2))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))))]
  priority := 9519
  description := "RUBI 3.5 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:10" "3 Logarithms/3.5 Miscellaneous logarithms.m#10"

/-- The heads `rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 3.5 #11 -/
def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction : CalculusRule where
  id := "integration.rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int 2)))) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.var "x")))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))))]
  priority := 9520
  description := "RUBI 3.5 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:11" "3 Logarithms/3.5 Miscellaneous logarithms.m#11"

/-- The heads `rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction.heads : List HeadSemantics := []

/-- RUBI 3.5 #12 -/
def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy : CalculusRule where
  id := "integration.rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.pow (.var "f") (.int 2))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "g", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))))]
  priority := 9521
  description := "RUBI 3.5 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:12" "3 Logarithms/3.5 Miscellaneous logarithms.m#12"

/-- The heads `rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.heads : List HeadSemantics := []

/-- RUBI 3.5 #9 -/
def rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction : CalculusRule where
  id := "integration.rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:9"
  shape := .antiderivRec; x := "x"
  body := (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.int 2)))) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.var "x")))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))))]
  priority := 9522
  description := "RUBI 3.5 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:9" "3 Logarithms/3.5 Miscellaneous logarithms.m#9"

/-- The heads `rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.int (-1))),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 3830
  description := "RUBI 3.5 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:14" "3 Logarithms/3.5 Miscellaneous logarithms.m#14"

/-- The heads `rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction.heads : List HeadSemantics := []

def rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction : CalculusRule where
  id := "integration.rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))))]
  independent := ["a", "b", "c", "m", "n", "p", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 3840
  description := "RUBI 3.5 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:16" "3 Logarithms/3.5 Miscellaneous logarithms.m#16"

/-- The heads `rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.heads : List HeadSemantics := []

def rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedForm"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "m", "n", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.int (-1))),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 3850
  description := "RUBI 3.5 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:17" "3 Logarithms/3.5 Miscellaneous logarithms.m#17"

/-- The heads `rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedForm.heads : List HeadSemantics := []

def rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q")))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.int (-1))),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 3860
  description := "RUBI 3.5 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:19" "3 Logarithms/3.5 Miscellaneous logarithms.m#19"

/-- The heads `rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction.heads : List HeadSemantics := []

def rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm : CalculusRule where
  id := "integration.rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "m", "n", "p", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 3870
  description := "RUBI 3.5 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:20" "3 Logarithms/3.5 Miscellaneous logarithms.m#20"

def rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction : CalculusRule where
  id := "integration.rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q")))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 3880
  description := "RUBI 3.5 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:21" "3 Logarithms/3.5 Miscellaneous logarithms.m#21"

/-- The heads `rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.heads : List HeadSemantics := []

def rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:22"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.var "m"))) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .mul (.var "f") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.pow (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.var "d") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "n")) (.app2 .mul (.var "d") (.var "m"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 3890
  description := "RUBI 3.5 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:22" "3 Logarithms/3.5 Miscellaneous logarithms.m#22"

/-- The heads `rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm.heads : List HeadSemantics := []

def rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "n"))) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "q"]
  conditions := [.eq (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "q"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "q") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 3900
  description := "RUBI 3.5 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:23" "3 Logarithms/3.5 Miscellaneous logarithms.m#23"

/-- The heads `rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.5 #8 -/
def rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReduction : CalculusRule where
  id := "integration.rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "n", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))))]
  priority := 5620
  description := "RUBI 3.5 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:8" "3 Logarithms/3.5 Miscellaneous logarithms.m#8"

/-- The heads `rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReduction.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.5 #15 -/
def rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting : CalculusRule where
  id := "integration.rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewriting"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")) (.pow (.var "x") (.int (-1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))))]
  independent := ["c", "n", "r", "a", "m", "b", "q", "p"]
  conditions := []
  priority := 203740
  description := "RUBI 3.5 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:15" "3 Logarithms/3.5 Miscellaneous logarithms.m#15"

/-- RUBI 3.5 #18 -/
def rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "u") (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1)))))]
  independent := ["u", "d", "m", "e", "c", "n", "r", "a", "b", "q"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.int (-1))),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203743
  description := "RUBI 3.5 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:18" "3 Logarithms/3.5 Miscellaneous logarithms.m#18"

/-- The heads `rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction.heads : List HeadSemantics := []

end

end OSR.Rubi
