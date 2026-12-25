module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter09.Section09_01Version4_16.StatedVersion4_16Rules009To027

@[expose] public section

/-!
# Rubi section 9.1: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 9.1 #26 for every function `u(x)` -/
def rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingFunctionFactor : CalculusRule := {rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting with
  id := "integration.rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x"))) (.app2 .mul (.int 2) (.var "p"))) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .int (.var "p"), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "p"]
  description := "RUBI 9.1 #26 for every function u(x)"}

/-- The heads `rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 9.1 #27 for every function `u(x)` -/
def rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingFunctionFactor : CalculusRule := {rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting with
  id := "integration.rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .int (.var "p"), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["a", "b", "n", "c", "n2", "p"]
  description := "RUBI 9.1 #27 for every function u(x)"}

/-- The heads `rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
