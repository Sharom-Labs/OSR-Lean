module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter07.Section07_03_06.Lemmas.Exponential
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

def rubi07_03_06Rule001ExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule001ExpOfArctanhRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:1"
  x := "x"
  shape := .antiderivRec
  body := Toolkit.exponentialOfNTimesArctanhOfAx
  result := .var "I1"
  integrals := [("I1", Toolkit.productExpression Toolkit.powerOfOnePlusAxToHalfOfNPlusOne (Toolkit.reciprocalExpression Toolkit.powerOfOneMinusAxTimesSqrtOfOneMinusASquaredXSquared))]
  independent := ["a","n"]
  conditions := []
  priority := 6764
  description := "Reduce the exponential of an odd integer times an inverse hyperbolic tangent."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := Toolkit.rubiFileExponentialsOfInverseHyperbolicTangent ++ "#1", license := some "MIT"}]}

/-- The heads `rubi07_03_06Rule001ExpOfArctanhRewriting` uses. -/
noncomputable def rubi07_03_06Rule001ExpOfArctanhRewriting.heads : List HeadSemantics := []

abbrev Section07_03_06.powerMOfCTimesX := Expr.pow (Toolkit.productExpression (.var "c") Toolkit.variableX) (.var "m")

/-- Rubi 7.3.6, release cell 2. -/
def rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:2"
  x := "x"
  shape := .antiderivRec
  body := Toolkit.productExpression Section07_03_06.powerMOfCTimesX Toolkit.exponentialOfNTimesArctanhOfAx
  result := .var "I1"
  integrals := [("I1", Toolkit.productExpression (Toolkit.productExpression Section07_03_06.powerMOfCTimesX Toolkit.powerOfOnePlusAxToHalfOfNPlusOne) (Toolkit.reciprocalExpression Toolkit.powerOfOneMinusAxTimesSqrtOfOneMinusASquaredXSquared))]
  independent := ["a","c","m","n"]
  conditions := []
  priority := 6765
  description := "Reduce the same exponential under a monomial weight."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := Toolkit.rubiFileExponentialsOfInverseHyperbolicTangent ++ "#2", license := some "MIT"}]}

/-- The heads `rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting` uses. -/
noncomputable def rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus

/-- Rubi 7.3.6, release cell 5. -/
def rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:5"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.var "d") (.var "x"))) (.var "p")) (Section07_03_06.exponentialExpression (Toolkit.productExpression (.var "n") (Toolkit.hyperbolicArctangentExpression (Toolkit.productExpression (.var "a") (.var "x"))))))
  result := (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.var "n")) (.var "I1"))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "c") (Toolkit.productExpression (.var "d") (.var "x"))) (Toolkit.sumExpression (.var "p") (Toolkit.productExpression (.int (-1)) (.var "n")))) (Toolkit.powerExpression (Toolkit.sumExpression (.int (1)) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.powerExpression (.var "a") (.int (2)))) (Toolkit.powerExpression (.var "x") (.int (2))))) (Toolkit.productExpression (.var "n") (Toolkit.powerExpression (.int (2)) (.int (-1)))))))]
  substs := []
  independent := ["a", "c", "d", "n", "p"]
  conditions := [.eq (Toolkit.sumExpression (Toolkit.productExpression (.var "a") (.var "c")) (.var "d")) (.int (0)), .int (Toolkit.productExpression (Toolkit.sumExpression (.var "n") (Toolkit.productExpression (.int (-1)) (.int (1)))) (Toolkit.powerExpression (.int (2)) (.int (-1)))), .int (Toolkit.productExpression (.int (2)) (.var "p")),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 6768
  description := "Rubi 7.3.6 cell 5 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#5", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:7"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1)))))) (.pow (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int (2))) (.pow (.var "c") (.int (2)))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)), .or (.int (.var "p")) (.gt (.var "c") (.int (0))),
    .ne (.var "u") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  independent := ["a", "c", "d", "n", "p", "u"]
  priority := 6770
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#7", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:9"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "d") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))) (.pow (.pow (.var "x") (.var "p")) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2)))) (.pow (.var "d") (.int (2))))) (.int (0)), .int (.var "p"),
    .ne (.var "u") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  independent := ["a", "c", "d", "n", "p", "u"]
  priority := 6772
  description := "Factor a reciprocal power under an inverse-angle exponential."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.3 #6 -/
def rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03 : CalculusRule where
  id := "integration.rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "n")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))))]
  independent := ["a", "c", "d", "e", "f", "m", "p", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .or (.or (.int (.var "p")) (.eq (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.eq (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 18628
  description := "RUBI 7.3.3 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:6" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#6"

/-- RUBI 7.3.6 #6 -/
def rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "n")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))))]
  independent := ["a", "c", "d", "e", "f", "m", "p", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .or (.or (.int (.var "p")) (.eq (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.eq (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 18629
  description := "RUBI 7.3.6 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:6" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#6"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.3.3 #3 -/
def rubi07_03_06Rule003ExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule003ExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:3"
  shape := .antiderivRec; x := "x"
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["n", "a"]
  conditions := []
  priority := 207541
  description := "RUBI 7.3.3 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:3" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#3"

/-- The heads `rubi07_03_06Rule003ExpOfArctanhRewriting` uses. -/
noncomputable def rubi07_03_06Rule003ExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.6 #4 -/
def rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["c", "m", "n", "a"]
  conditions := []
  priority := 207542
  description := "Rubi 4.17.3.0 7.3.6 #4"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#4"

/-- The heads `rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting` uses. -/
noncomputable def rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #8 -/
def rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["u", "c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .ge (.int 0) (.var "c")]
  priority := 207546
  description := "RUBI 7.3.3 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:8" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#8"

/-- RUBI 7.3.3 #10 -/
def rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.pow (.int (-1)) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.var "c") (.var "p"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 207548
  description := "RUBI 7.3.3 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:10" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#10"

/-- The heads `rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #11 -/
def rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["u", "c", "d", "p", "n", "a"]
  conditions := []
  priority := 207549
  description := "RUBI 7.3.3 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:11" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#11"

end

end OSR.Rubi
