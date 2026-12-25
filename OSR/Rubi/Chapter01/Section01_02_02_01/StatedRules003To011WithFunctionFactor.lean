module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules002To042AndVersion4_16Rules001To004
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedLocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.2.2.1: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.2.1 #3 for every function `u(x)` -/
def rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingFunctionFactor : CalculusRule := {rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .int (.var "p"), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "n", "n2", "p"]
  description := "RUBI 1.2.2.1 #3 for every function u(x)"}

/-- The heads `rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.2.2.1 #4 for every function `u(x)` -/
def rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor : CalculusRule := {rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0), .nint (.var "p"), .int (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "n") (.int 0), .ne (.var "q") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)]
  independent := ["d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  description := "RUBI 1.2.2.1 #4 for every function u(x)"}

/-- The heads `rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.2.2.1 #6 for every function `u(x)` -/
def rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedFunctionFactor : CalculusRule := {rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.app2 .mul (.int 2) (.var "p"))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "c") (.int 0)]
  independent := ["d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  description := "RUBI 1.2.2.1 #6 for every function u(x)"}

/-- The heads `rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedFunctionFactor` uses, with their registered meanings. -/
def rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.2.2.1 #6 for every function `u(x)` -/
def rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor : CalculusRule := {rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int 2) (.var "p")))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0), .ne (.var "c") (.int 0), .ne (.var "e") (.int 0), .ne (.var "n") (.int 0)]
  independent := ["d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  description := "RUBI 1.2.2.1 #6 for every function u(x)"}

/-- The heads `rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.2.2.1 #9 for every function `u(x)` -/
def rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingFunctionFactor : CalculusRule := {rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.var "n")))) (.var "p")))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .eq (.app2 .add (.var "p") (.var "q")) (.int 0), .or (.int (.var "q")) (.gt (.var "d") (.int 0)), .or (.int (.var "q")) (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "c") (.int (-1)))) (.int 0)), .ne (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "c") (.int (-1)))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "n") (.int 0)]
  independent := ["a", "c", "d", "e", "n", "n2", "p", "q"]
  description := "RUBI 1.2.2.1 #9 for every function u(x)"}

/-- The heads `rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.2.2.1 #10 for every function `u(x)` -/
def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor : CalculusRule := {rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p")))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .or (.int (.var "p")) (.gt (.var "a") (.int 0)), .or (.int (.var "p")) (.gt (.var "d") (.int 0)), .or (.int (.var "p")) (.gt (.int 0) (.var "c")), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "n") (.int 0), .ne (.var "q") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "p", "q"]
  description := "RUBI 1.2.2.1 #10 for every function u(x)"}

/-- The heads `rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.2.2.1 #10 for every function `u(x)` -/
def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingRealConstantsNondegenerateFunctionFactor : CalculusRule where
  id := "integration.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingRealConstantsNondegenerateFunctionFactor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:10"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p")))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .or (.int (.var "p")) (.gt (.var "a") (.int 0)), .or (.int (.var "p")) (.gt (.var "d") (.int 0)), .or (.int (.var "p")) (.gt (.int 0) (.var "c")), .or (.int (.var "p")) (.gt (.pow (.var "e") (.int 2)) (.int 0)), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "p", "q"]
  priority := 1424
  description := "RUBI 1.2.2.1 #10 for every function u(x)"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingRealConstantsNondegenerateFunctionFactor` uses, with their registered meanings. -/
def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingRealConstantsNondegenerateFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.2.2.1 #11 for every function `u(x)` -/
def rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingFunctionFactor : CalculusRule := {rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p")))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .or (.int (.var "p")) (.gt (.var "a") (.int 0)), .or (.int (.var "p")) (.gt (.var "d") (.int 0)), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "n") (.int 0), .ne (.var "q") (.int 0), .ne (.var "a") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["a", "c", "d", "e", "n", "n2", "p", "q"]
  description := "RUBI 1.2.2.1 #11 for every function u(x)"}

/-- The heads `rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
