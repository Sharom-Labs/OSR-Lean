module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules001To032

@[expose] public section

/-!
# Rubi section 7.5.2: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.5.2 #17 for every function `u(x)` -/
def rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewritingFunctionFactor : CalculusRule := {rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting with
  id := "integration.rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.int (-1)))) (.var "m"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arccosh (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1)))))) (.var "m")))]
  conditions := []
  independent := ["c", "a", "b", "n", "m"]
  description := "RUBI 7.5.2 #17 for every function u(x)"}

/-- The heads `rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #18 for every function `u(x)` -/
def rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewritingFunctionFactor : CalculusRule := {rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting with
  id := "integration.rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.int (-1)))) (.var "m"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arcsinh (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1)))))) (.var "m")))]
  conditions := []
  independent := ["c", "a", "b", "n", "m"]
  description := "RUBI 7.5.2 #18 for every function u(x)"}

/-- The heads `rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
