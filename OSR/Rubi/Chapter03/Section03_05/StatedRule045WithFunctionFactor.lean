module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045

@[expose] public section

/-!
# Rubi section 3.5: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.5 #45 for every function `u(x)` -/
def rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor : CalculusRule := {rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting with
  id := "integration.rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "r"))) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .mul (.var "p") (.var "r")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "r"))))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p")))]
  conditions := [.int (.var "p"), .ne (.var "a") (.int 0), .ne (.var "m") (.int 0), .ne (.var "b") (.int 0), .ne (.var "r") (.int 0), .ne (.var "c") (.int 0), .ne (.var "n") (.int 0), .ne (.var "q") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "m", "n", "p", "q", "r"]
  description := "RUBI 3.5 #45 for every function u(x)"}

/-- The heads `rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
