module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules003To048
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedLocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.1.2.3: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.2.3 #2 for every function `u(x)` -/
def rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingFunctionFactor : CalculusRule := {rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .int (.var "p"), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "p") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "q") (.int 0)]
  independent := ["a", "b", "n", "p", "c", "d", "q"]
  description := "RUBI 1.1.2.3 #2 for every function u(x)"}

/-- The heads `rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.2.3 #3 for every function `u(x)` -/
def rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficientsFunctionFactor : CalculusRule := {rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients with
  id := "integration.rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficientsFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .or (.int (.var "p")) (.gt (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0)), .ne (.var "d") (.int 0)]
  independent := ["a", "b", "n", "p", "c", "d", "q"]
  description := "RUBI 1.1.2.3 #3 for every function u(x)"}

/-- The heads `rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficientsFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficientsFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.2.3 #4 for every function `u(x)` -/
def rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactor : CalculusRule := {rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .or (.int (.var "p")) (.defined (.app1 .ln (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))))), .ne (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0), .ne (.var "n") (.int 0)]
  independent := ["a", "b", "n", "p", "c", "d", "q"]
  description := "RUBI 1.1.2.3 #4 for every function u(x)"}

/-- The heads `rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
