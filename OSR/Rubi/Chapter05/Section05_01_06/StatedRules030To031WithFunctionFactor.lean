module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules001To037

@[expose] public section

/-!
# Rubi section 5.1.6: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 5.1.6 #30 for every function `u(x)` -/
def rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor : CalculusRule := {rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting with
  id := "integration.rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arcsin (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.var "m"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arcsin (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1))))) (.int (-1)))) (.var "m")))]
  conditions := [.ne (.var "c") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "m") (.int 0)]
  independent := ["c", "a", "b", "n", "m"]
  description := "RUBI 5.1.6 #30 for every function u(x)"}

/-- The heads `rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 5.1.6 #31 for every function `u(x)` -/
def rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor : CalculusRule := {rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting with
  id := "integration.rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arccos (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.var "m"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .arccos (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "c") (.int (-1))))) (.int (-1)))) (.var "m")))]
  conditions := [.ne (.var "c") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "m") (.int 0)]
  independent := ["c", "a", "b", "n", "m"]
  description := "RUBI 5.1.6 #31 for every function u(x)"}

/-- The heads `rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
