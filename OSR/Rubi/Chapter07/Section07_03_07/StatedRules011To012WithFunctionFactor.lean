module

public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules001To012OfArctanhOrArccothOfBinomialPowerOrLinearInExp

@[expose] public section

/-!
# Rubi section 7.3.7: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.3.7 #11 for every function `u(x)` -/
def rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewritingFunctionFactor : CalculusRule := {rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting with
  id := "integration.rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.var "m"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arctanh (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1))))) (.int (-1)))) (.var "m")))]
  conditions := [.ne (.var "c") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "m") (.int 0)]
  independent := ["a", "b", "c", "m", "n"]
  description := "RUBI 7.3.7 #11 for every function u(x)"}

/-- The heads `rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.7 #12 for every function `u(x)` -/
def rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewritingFunctionFactor : CalculusRule := {rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting with
  id := "integration.rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.int (-1)))) (.var "m"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arctanh (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1)))))) (.var "m")))]
  conditions := []
  independent := ["a", "b", "c", "m", "n"]
  description := "RUBI 7.3.7 #12 for every function u(x)"}

/-- The heads `rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
