module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_03_03.StatedLocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.3.3: the factor `Fx` is any function of `x`

In RUBI the factor `Fx` of these rules is any expression.  Here it is a function `Fx(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.3.3 #21 for every function `Fx(x)` -/
def rubi01_03_03Rule021PowerOfXPowerSumRewritingFunctionFactor : CalculusRule := {rubi01_03_03Rule021PowerOfXPowerSumRewriting with
  id := "integration.rubi01_03_03Rule021PowerOfXPowerSumRewritingFunctionFactor"
  body := .app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "p")) (.fn "Fx" (.args [(.var "x")]))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))) (.fn "Fx" (.args [(.var "x")])))]
  conditions := [.ne (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))) (.int 0), .ne (.var "b") (.int 0)]
  independent := ["a", "r", "b", "s", "p"]
  description := "RUBI 1.3.3 #21 for every function Fx(x)"}

/-- The heads `rubi01_03_03Rule021PowerOfXPowerSumRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_03_03Rule021PowerOfXPowerSumRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
