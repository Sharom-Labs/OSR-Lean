module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter09.Section09_03.StatedRules009To068
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 9.3: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Toolkit OSR.Rubi.Stated.Common

/-- RUBI 9.3 #10 for every function `u(x)` -/
def rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor : CalculusRule where
  id := "integration.rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor"
  legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:5"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.var "m"))
  result := .app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.var "m")) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.app2 .mul (.int (-1)) (.var "m"))))]
  conditions := [.int (.var "m"), .gt (.int 0) (.var "m"), .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "f") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0)]
  independent := ["e", "a", "b", "n", "f", "c", "d", "m"]
  priority := 208148
  description := "RUBI 9.3 #10 for every function u(x)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:5" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#5"

/-- The heads `rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor` uses, with their registered meanings. -/
def rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 9.3 #11 for every function `u(x)` -/
def rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor : CalculusRule where
  id := "integration.rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor"
  legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:6"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.var "m"))
  result := .app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.var "m")) (.var "I1")
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .mul (.var "m") (.var "n")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.app2 .mul (.int (-1)) (.var "m"))))]
  conditions := [.int (.var "m"), .gt (.int 0) (.var "m"), .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "f") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.int 0)]
  independent := ["e", "a", "b", "n", "f", "c", "d", "m"]
  priority := 208149
  description := "RUBI 9.3 #11 for every function u(x)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:6" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#6"

/-- The heads `rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor` uses, with their registered meanings. -/
def rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 9.3 #51 for every function `u(x)` -/
def rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingNondegenerateFunctionFactor : CalculusRule where
  id := "integration.rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingNondegenerateFunctionFactor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:9 Miscellaneous/9.3 Miscellaneous integration rules.m:51"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.app2 .root (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2)))) (.int (-1)))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2))))) (.pow (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "m")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1))))]
  conditions := [.or (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "c"))) (.int 0)) (.ne (.app2 .mul (.int 2) (.var "m")) (.var "n"))]
  independent := ["a", "b", "c", "m", "n"]
  excluded := [(.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int 2))))]
  priority := 7359
  description := "RUBI 9.3 #51 for every function u(x)"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "9 Miscellaneous/9.3 Miscellaneous integration rules.m#51", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingNondegenerateFunctionFactor` uses, with their registered meanings. -/
def rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingNondegenerateFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 9.3 #65 for every function `u(x)` -/
def rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueFormFunctionFactor : CalculusRule where
  id := "integration.rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueFormFunctionFactor"
  legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:22"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "m")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))
  result := .app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "m")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "m") (.var "p"))) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "m") (.var "p"))))]
  conditions := [.eq (.app2 .add (.var "a") (.var "d")) (.int 0), .eq (.app2 .add (.var "b") (.var "c")) (.int 0), .eq (.app2 .add (.var "m") (.var "n")) (.int 0), .eq (.app2 .add (.var "p") (.var "q")) (.int 0)]
  independent := ["a", "b", "m", "p", "c", "d", "n", "q"]
  priority := 208202
  description := "RUBI 9.3 #65 for every function u(x)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:22" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#22"

/-- The heads `rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueFormFunctionFactor` uses, with their registered meanings. -/
def rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueFormFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 9.3 #65 for every function `u(x)` -/
def rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCutsFunctionFactor : CalculusRule where
  id := "integration.rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCutsFunctionFactor"
  legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:22"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "m")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))
  result := .app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "m")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.pow (.var "x") (.app2 .mul (.var "m") (.var "p"))) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .mul (.var "m") (.var "p"))))]
  conditions := [.eq (.app2 .add (.var "a") (.var "d")) (.int 0), .eq (.app2 .add (.var "b") (.var "c")) (.int 0), .eq (.app2 .add (.var "m") (.var "n")) (.int 0), .eq (.app2 .add (.var "p") (.var "q")) (.int 0)]
  independent := ["a", "b", "m", "p", "c", "d", "n", "q"]
  offCutComplex := [(.var "x")]
  priority := 208202
  description := "RUBI 9.3 #65 for every function u(x)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:22" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#22"

/-- The heads `rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCutsFunctionFactor` uses, with their registered meanings. -/
def rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCutsFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 9.3 #66 for every function `u(x)` -/
def rubi09_03Rule066FunctionTimesTrinomialPowerRewritingFunctionFactor : CalculusRule := {rubi09_03Rule066FunctionTimesTrinomialPowerRewriting with
  id := "integration.rubi09_03Rule066FunctionTimesTrinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["a", "b", "n", "c", "n2", "p"]
  description := "RUBI 9.3 #66 for every function u(x)"}

/-- The heads `rubi09_03Rule066FunctionTimesTrinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi09_03Rule066FunctionTimesTrinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
