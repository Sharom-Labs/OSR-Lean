module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064

@[expose] public section

/-!
# Rubi section 5.3.7: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 5.3.7 #11 for every function `u(x)` -/
def rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewritingFunctionFactor : CalculusRule := {rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting with
  id := "integration.rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arctan (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.var "m"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arctan (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1))))) (.int (-1)))) (.var "m")))]
  conditions := [.ne (.var "c") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "m") (.int 0)]
  independent := ["a", "b", "c", "m", "n"]
  description := "RUBI 5.3.7 #11 for every function u(x)"}

/-- The heads `rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 5.3.7 #12 for every function `u(x)` -/
def rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewritingFunctionFactor : CalculusRule := {rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting with
  id := "integration.rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.int (-1)))) (.var "m"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arctan (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1)))))) (.var "m")))]
  conditions := []
  independent := ["a", "b", "c", "m", "n"]
  description := "RUBI 5.3.7 #12 for every function u(x)"}

/-- The heads `rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
