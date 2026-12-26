module

public import OSR.Rubi.Chapter07.Section07_03_06.StatedConstantFactor
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules008To031
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules013To037OfExpOfArctanhTimesPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules041To047OfExpOfArctanhOfLinear
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules067To088WithExpOfArccoth

@[expose] public section

/-!
# Rubi section 7.3.6: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.3.6 #7 for every function `u(x)` -/
def rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingFunctionFactor : CalculusRule := {rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting with
  id := "integration.rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0), .or (.int (.var "p")) (.gt (.var "c") (.int 0)), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "p") (.int 0), .ne (.var "n") (.int 0), .ne (.var "a") (.int 0)]
  independent := ["a", "c", "d", "n", "p"]
  description := "RUBI 7.3.6 #7 for every function u(x)"}

/-- The heads `rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.6 #8 for every function `u(x)` -/
def rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficientsFunctionFactor : CalculusRule := {rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficients with
  id := "integration.rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficientsFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0), .nint (.var "p")]
  independent := ["c", "d", "p", "n", "a"]
  description := "RUBI 7.3.6 #8 for every function u(x)"}

/-- The heads `rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficientsFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewritingAnyCoefficientsFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.6 #11 for every function `u(x)` -/
def rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor : CalculusRule := {rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting with
  id := "integration.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1))))]
  conditions := []
  independent := ["c", "d", "p", "n", "a"]
  description := "RUBI 7.3.6 #11 for every function u(x)"}

/-- The heads `rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.6 #44 for every function `u(x)` -/
def rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingFunctionFactor : CalculusRule := {rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting with
  id := "integration.rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.int 0), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.var "e") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))))) (.int 0), .or (.int (.var "p")) (.gt (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.int (-1)))) (.int 0)), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "p") (.int 0), .ne (.var "n") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  description := "RUBI 7.3.6 #44 for every function u(x)"}

/-- The heads `rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.6 #44 for every function `u(x)` -/
def rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCutsFunctionFactor : CalculusRule where
  id := "integration.rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCutsFunctionFactor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:44"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := .app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.int (-1)))) (.var "p")) (.var "I1")
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.int 0), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.var "e") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))))) (.int 0), .or (.int (.var "p")) (.gt (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.int (-1)))) (.int 0)), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))), (.app2 .sub (.int 1) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 6805
  description := "RUBI 7.3.6 #44 for every function u(x)"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#44", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCutsFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCutsFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.6 #46 for every function `u(x)` -/
def rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor : CalculusRule := {rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewriting with
  id := "integration.rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "c") (.int (-1))))) (.int (-1)))))))]
  conditions := [.ne (.var "n") (.int 0), .ne (.var "c") (.int 0), .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "n"]
  description := "RUBI 7.3.6 #46 for every function u(x)"}

/-- The heads `rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_06Rule046FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.6 #47 for every function `u(x)` -/
def rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor : CalculusRule where
  id := "integration.rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:47"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))
  result := .app2 .mul (.pow (.int (-1)) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))), .ne (.var "a") (.int 0)]
  independent := ["a", "n"]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))), (.app2 .sub (.int 1) (.app2 .mul (.var "a") (.var "x")))]
  priority := 6808
  description := "RUBI 7.3.6 #47 for every function u(x)"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#47", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.6 #66 for every function `u(x)` -/
def rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewritingFunctionFactor : CalculusRule := {rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewriting with
  id := "integration.rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))]
  conditions := [.or (.int (.var "p")) (.defined (.app1 .ln (.var "c"))), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)]
  independent := ["c", "d", "p", "n", "a"]
  description := "RUBI 7.3.6 #66 for every function u(x)"}

/-- The heads `rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_06Rule066FunctionTimesBinomialPowerTimesExpOfArccothRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.6 #82 for every function `u(x)` -/
def rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor : CalculusRule := {rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting with
  id := "integration.rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))), .ne (.var "n") (.int 0), .ne (.var "c") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "n"]
  description := "RUBI 7.3.6 #82 for every function u(x)"}

/-- The heads `rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.6 #9 for every function `u(x)` -/
def rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor : CalculusRule := {rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting with
  id := "integration.rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))) (.pow (.pow (.var "x") (.var "p")) (.int (-1))))]
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0), .int (.var "p"), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "p") (.int 0), .ne (.var "n") (.int 0), .ne (.var "a") (.int 0)]
  independent := ["a", "c", "d", "n", "p"]
  description := "RUBI 7.3.6 #9 for every function u(x)"}

/-- The heads `rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.6 #36 for every function `u(x)` -/
def rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor : CalculusRule := {rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting with
  id := "integration.rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0), .int (.var "p")]
  independent := ["a", "c", "d", "n", "p"]
  description := "RUBI 7.3.6 #36 for every function u(x)"}

/-- The heads `rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 7.3.6 #88 for every function `u(x)` -/
def rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewritingFunctionFactor : CalculusRule := {rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting with
  id := "integration.rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))) (.int (-1))))))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "c") (.int (-1)))))))))]
  conditions := []
  independent := ["a", "b", "c", "n"]
  description := "RUBI 7.3.6 #88 for every function u(x)"}

/-- The heads `rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
