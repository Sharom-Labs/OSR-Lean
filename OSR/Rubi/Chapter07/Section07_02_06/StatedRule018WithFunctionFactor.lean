module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules001To021

@[expose] public section

/-!
# Rubi section 7.2.6: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.2.6 #18 for every function `u(x)` -/
def rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor : CalculusRule := {rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting with
  id := "integration.rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arccosh (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.var "m"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arccosh (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1))))) (.int (-1)))) (.var "m")))]
  conditions := [.ne (.var "c") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "m") (.int 0)]
  independent := ["c", "a", "b", "n", "m"]
  description := "RUBI 7.2.6 #18 for every function u(x)"}

/-- The heads `rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
