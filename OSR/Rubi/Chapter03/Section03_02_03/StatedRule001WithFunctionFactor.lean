module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRules001To016

@[expose] public section

/-!
# Rubi section 3.2.3: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.2.3 #1 for every function `u(x)` -/
def rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor : CalculusRule := {rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting with
  id := "integration.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.var "p")) (.var "f")) (.pow (.pow (.var "d") (.var "p")) (.int (-1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "p") (.var "q")))) (.var "r")))) (.var "s")))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .int (.var "p"), .ne (.var "e") (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne (.var "p") (.int 0), .ne (.var "d") (.int 0), .ne (.var "q") (.int 0), .ne (.var "r") (.int 0), .ne (.var "s") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "p", "q", "r", "s"]
  description := "RUBI 3.2.3 #1 for every function u(x)"}

/-- The heads `rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
