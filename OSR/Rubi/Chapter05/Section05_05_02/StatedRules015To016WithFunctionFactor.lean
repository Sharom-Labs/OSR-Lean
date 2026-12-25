module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules001To016

@[expose] public section

/-!
# Rubi section 5.5.2: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 5.5.2 #15 for every function `u(x)` -/
def rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewritingFunctionFactor : CalculusRule := {rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting with
  id := "integration.rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arccos (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.int (-1)))) (.var "m"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arccos (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1)))))) (.var "m")))]
  conditions := []
  independent := ["c", "a", "b", "n", "m"]
  description := "RUBI 5.5.2 #15 for every function u(x)"}

/-- The heads `rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 5.5.2 #16 for every function `u(x)` -/
def rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewritingFunctionFactor : CalculusRule := {rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting with
  id := "integration.rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.int (-1)))) (.var "m"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arcsin (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1)))))) (.var "m")))]
  conditions := []
  independent := ["c", "a", "b", "n", "m"]
  description := "RUBI 5.5.2 #16 for every function u(x)"}

/-- The heads `rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
