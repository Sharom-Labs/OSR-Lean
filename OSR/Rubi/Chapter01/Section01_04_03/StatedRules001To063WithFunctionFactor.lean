module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063

@[expose] public section

/-!
# Rubi section 1.4.3: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.4.3 #1 for every function `u(x)` -/
def rubi01_04_03Rule001FunctionOverSqrtLinearExpansionFunctionFactor : CalculusRule := {rubi01_04_03Rule001FunctionOverSqrtLinearExpansion with
  id := "integration.rubi01_04_03Rule001FunctionOverSqrtLinearExpansionFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1)))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.pow (.var "x") (.int (-1)))), ("I2", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.pow (.var "x") (.int (-1))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.var "d") (.int 0)]
  independent := ["e", "a", "b", "f", "c", "d"]
  description := "RUBI 1.4.3 #1 for every function u(x)"}

/-- The heads `rubi01_04_03Rule001FunctionOverSqrtLinearExpansionFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_03Rule001FunctionOverSqrtLinearExpansionFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.3 #2 for every function `u(x)` -/
def rubi01_04_03Rule002FunctionOverSqrtLinearExpansionFunctionFactor : CalculusRule := {rubi01_04_03Rule002FunctionOverSqrtLinearExpansion with
  id := "integration.rubi01_04_03Rule002FunctionOverSqrtLinearExpansionFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1)))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))), ("I2", .app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.var "d") (.int 0)]
  independent := ["e", "a", "b", "f", "c", "d"]
  description := "RUBI 1.4.3 #2 for every function u(x)"}

/-- The heads `rubi01_04_03Rule002FunctionOverSqrtLinearExpansionFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_03Rule002FunctionOverSqrtLinearExpansionFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.3 #3 for every function `u(x)` -/
def rubi01_04_03Rule003FunctionOverSqrtLinearExpansionFunctionFactor : CalculusRule := {rubi01_04_03Rule003FunctionOverSqrtLinearExpansion with
  id := "integration.rubi01_04_03Rule003FunctionOverSqrtLinearExpansionFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1)))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.var "x"))) (.int (-1)))), ("I2", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.var "x"))) (.int (-1))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.var "d") (.int 0)]
  independent := ["e", "a", "b", "f", "c", "d"]
  description := "RUBI 1.4.3 #3 for every function u(x)"}

/-- The heads `rubi01_04_03Rule003FunctionOverSqrtLinearExpansionFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_03Rule003FunctionOverSqrtLinearExpansionFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.3 #4 for every function `u(x)` -/
def rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerateFunctionFactor : CalculusRule where
  id := "integration.rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerateFunctionFactor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m:4"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "p")))) (.int 2)))) (.int (-1)))
  result := .app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "a") (.var "c")) (.int (-1)))) (.var "I2"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.var "n"))), ("I2", .app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int 2)))]
  conditions := [.eq (.var "p") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "n") (.int 0), .ne (.var "c") (.int 0), .ne (.var "b") (.int 0), .ne (.var "a") (.int 0)]
  independent := ["a", "b", "c", "d", "n", "p"]
  priority := 2591
  description := "RUBI 1.4.3 #4 for every function u(x)"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerateFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerateFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.3 #63 for every function `u(x)` -/
def rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansionFunctionFactor : CalculusRule := {rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion with
  id := "integration.rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansionFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2)))) (.int (-1)))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.var "n")))) (.int (-1)))), ("I2", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .add (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.var "n")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "n") (.int 0), .ne (.var "e") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n"]
  description := "RUBI 1.4.3 #63 for every function u(x)"}

/-- The heads `rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansionFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansionFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
