module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_01_07.StatedRules001To014AndVersion4_16Rules003To011

@[expose] public section

/-!
# Rubi section 1.1.1.7: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.1.7 #3 for every function `u(x)` -/
def rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor : CalculusRule := {rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "q")))) (.var "n"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.var "n")))]
  conditions := [.int (.var "n"), .gt (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0), .ne (.var "m") (.int 0), .ne (.var "a") (.int 0), .ne (.var "p") (.int 0), .ne (.var "b") (.int 0), .ne (.var "q") (.int 0), .ne (.var "n") (.int 0)]
  independent := ["m", "a", "p", "b", "q", "n"]
  description := "RUBI 1.1.1.7 #3 for every function u(x)"}

/-- The heads `rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.7 #4 for every function `u(x)` -/
def rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor : CalculusRule := {rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "q")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "r")))) (.var "n"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.var "p")))))) (.var "n")))]
  conditions := [.int (.var "n"), .gt (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0), .gt (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0), .ne (.var "m") (.int 0), .ne (.var "a") (.int 0), .ne (.var "p") (.int 0), .ne (.var "b") (.int 0), .ne (.var "q") (.int 0), .ne (.var "c") (.int 0), .ne (.var "r") (.int 0), .ne (.var "n") (.int 0)]
  independent := ["m", "a", "p", "b", "q", "c", "r", "n"]
  description := "RUBI 1.1.1.7 #4 for every function u(x)"}

/-- The heads `rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.7 #7 for every function `u(x)` -/
def rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewritingFunctionFactor : CalculusRule := {rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "q")))) (.var "n"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.var "n")))]
  conditions := [.int (.var "n"), .gt (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0), .ne (.var "a") (.int 0), .ne (.var "p") (.int 0), .ne (.var "b") (.int 0), .ne (.var "q") (.int 0), .ne (.var "n") (.int 0)]
  independent := ["a", "p", "b", "q", "n"]
  description := "RUBI 1.1.1.7 #7 for every function u(x)"}

/-- The heads `rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.7 #8 for every function `u(x)` -/
def rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewritingFunctionFactor : CalculusRule := {rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "p"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "q")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "r")))) (.var "n"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.var "p")))))) (.var "n")))]
  conditions := [.int (.var "n"), .gt (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0), .gt (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0), .ne (.var "a") (.int 0), .ne (.var "p") (.int 0), .ne (.var "b") (.int 0), .ne (.var "q") (.int 0), .ne (.var "c") (.int 0), .ne (.var "r") (.int 0), .ne (.var "n") (.int 0)]
  independent := ["a", "p", "b", "q", "c", "r", "n"]
  description := "RUBI 1.1.1.7 #8 for every function u(x)"}

/-- The heads `rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
