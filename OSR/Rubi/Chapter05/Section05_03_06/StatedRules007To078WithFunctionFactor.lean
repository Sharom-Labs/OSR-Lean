module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078

@[expose] public section

/-!
# Rubi section 5.3.6: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 5.3.6 #42 for every function `u(x)` -/
def rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewritingFunctionFactor : CalculusRule := {rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting with
  id := "integration.rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "c") (.int (-1))))) (.int (-1)))))))]
  conditions := [.ne (.var "n") (.int 0), .ne (.var "c") (.int 0), .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "n"]
  description := "RUBI 5.3.6 #42 for every function u(x)"}

/-- The heads `rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #7 for every function `u(x)` -/
def rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor : CalculusRule := {rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting with
  id := "integration.rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.var "x") (.var "p")) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))]
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0), .int (.var "p"), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "p") (.int 0), .ne (.var "n") (.int 0), .ne (.var "a") (.int 0)]
  independent := ["a", "c", "d", "n", "p"]
  description := "RUBI 5.3.6 #7 for every function u(x)"}

/-- The heads `rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #32 for every function `u(x)` -/
def rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor : CalculusRule := {rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting with
  id := "integration.rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "d"))) (.int 0), .int (.var "p")]
  independent := ["a", "c", "d", "n", "p"]
  description := "RUBI 5.3.6 #32 for every function u(x)"}

/-- The heads `rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 5.3.6 #78 for every function `u(x)` -/
def rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewritingFunctionFactor : CalculusRule := {rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting with
  id := "integration.rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))) (.int (-1))))))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "c") (.int (-1)))))))))]
  conditions := []
  independent := ["a", "b", "c", "n"]
  description := "RUBI 5.3.6 #78 for every function u(x)"}

/-- The heads `rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
