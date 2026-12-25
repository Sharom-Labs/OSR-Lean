module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRule002
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedLocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.1.1.2: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.1.2 #1 for every function `u(x)` -/
def rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor : CalculusRule := {rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting with
  id := "integration.rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.var "n"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .int (.var "m"), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "m") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "n") (.int 0)]
  independent := ["a", "b", "m", "c", "d", "n"]
  description := "RUBI 1.1.1.2 #1 for every function u(x)"}

/-- The heads `rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.2 #2 for every function `u(x)` -/
def rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor : CalculusRule := {rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients with
  id := "integration.rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.var "n"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .or (.int (.var "m")) (.gt (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0)), .ne (.var "d") (.int 0)]
  independent := ["a", "b", "m", "c", "d", "n"]
  description := "RUBI 1.1.1.2 #2 for every function u(x)"}

/-- The heads `rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.2 #3 for every function `u(x)` -/
def rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor : CalculusRule := {rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting with
  id := "integration.rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.var "n"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .or (.int (.var "m")) (.defined (.app1 .ln (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))))), .ne (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0)]
  independent := ["a", "b", "m", "c", "d", "n"]
  description := "RUBI 1.1.1.2 #3 for every function u(x)"}

/-- The heads `rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
