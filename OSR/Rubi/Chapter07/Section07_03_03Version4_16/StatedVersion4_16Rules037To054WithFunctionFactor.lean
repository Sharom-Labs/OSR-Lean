module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedVersion4_16Rules002To055
public import OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedLocallyConstantFactor
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 7.3.3: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Toolkit OSR.Rubi.Stated.Common

/-- RUBI 7.3.3 #37 for every function `u(x)` -/
def rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealFormFunctionFactor : CalculusRule where
  id := "integration.rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealFormFunctionFactor"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:37"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))
  result := .app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.var "p"))) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0), .ne (.var "a") (.int 0)]
  independent := ["c", "d", "p", "n", "a"]
  priority := 207337
  description := "RUBI 7.3.3 #37 for every function u(x)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:37" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#37"

/-- The heads `rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealFormFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealFormFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #37 for every function `u(x)` -/
def rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor : CalculusRule := {rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting with
  id := "integration.rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0), .ne (.var "a") (.int 0)]
  independent := ["c", "d", "p", "n", "a"]
  description := "RUBI 7.3.3 #37 for every function u(x)"}

/-- The heads `rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #38 for every function `u(x)` -/
def rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealFormFunctionFactor : CalculusRule where
  id := "integration.rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealFormFunctionFactor"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:38"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))
  result := .app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "d") (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "d") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)]
  independent := ["c", "d", "p", "n", "a"]
  priority := 207338
  description := "RUBI 7.3.3 #38 for every function u(x)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:38" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#38"

/-- The heads `rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealFormFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealFormFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #38 for every function `u(x)` -/
def rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor : CalculusRule := {rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting with
  id := "integration.rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "d") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)]
  independent := ["c", "d", "p", "n", "a"]
  description := "RUBI 7.3.3 #38 for every function u(x)"}

/-- The heads `rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #53 for every function `u(x)` -/
def rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewritingFunctionFactor : CalculusRule := {rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting with
  id := "integration.rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))]
  conditions := [.int (.var "p"), .ne (.var "d") (.int 0)]
  independent := ["c", "d", "p", "n", "a"]
  description := "RUBI 7.3.3 #53 for every function u(x)"}

/-- The heads `rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #54 for every function `u(x)` -/
def rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingRealFormFunctionFactor : CalculusRule where
  id := "integration.rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingRealFormFunctionFactor"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:54"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))
  result := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "c") (.int 0)]
  independent := ["c", "d", "p", "n", "a"]
  priority := 207343
  description := "RUBI 7.3.3 #54 for every function u(x)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:54" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#54"

/-- The heads `rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingRealFormFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingRealFormFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #54 for every function `u(x)` -/
def rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingFunctionFactor : CalculusRule := {rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting with
  id := "integration.rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "c") (.int 0)]
  independent := ["c", "d", "p", "n", "a"]
  description := "RUBI 7.3.3 #54 for every function u(x)"}

/-- The heads `rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
