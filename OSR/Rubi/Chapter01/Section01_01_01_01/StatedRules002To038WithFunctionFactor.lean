module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedLocallyConstantFactor
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.1.1: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.1.1 #2 for every function `u(x)` -/
def rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor : CalculusRule := {rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting with
  id := "integration.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p")))]
  conditions := [.eq (.var "a") (.int 0)]
  independent := ["a", "b", "n", "p"]
  description := "RUBI 1.1.1.1 #2 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #3 for every function `u(x)` -/
def rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewritingFunctionFactor : CalculusRule := {rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting with
  id := "integration.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "a") (.var "p")))]
  conditions := [.eq (.var "b") (.int 0)]
  independent := ["a", "b", "n", "p"]
  description := "RUBI 1.1.1.1 #3 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #4 for every function `u(x)` -/
def rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewritingFunctionFactor : CalculusRule := {rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting with
  id := "integration.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")))]
  conditions := [.eq (.var "j") (.app2 .mul (.int 2) (.var "n")), .eq (.var "a") (.int 0)]
  independent := ["a", "b", "c", "j", "n", "p"]
  description := "RUBI 1.1.1.1 #4 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #5 for every function `u(x)` -/
def rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewritingFunctionFactor : CalculusRule := {rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting with
  id := "integration.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")))]
  conditions := [.eq (.var "j") (.app2 .mul (.int 2) (.var "n")), .eq (.var "b") (.int 0)]
  independent := ["a", "b", "c", "j", "n", "p"]
  description := "RUBI 1.1.1.1 #5 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #6 for every function `u(x)` -/
def rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewritingFunctionFactor : CalculusRule := {rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting with
  id := "integration.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))]
  conditions := [.eq (.var "j") (.app2 .mul (.int 2) (.var "n")), .eq (.var "c") (.int 0)]
  independent := ["a", "b", "c", "j", "n", "p"]
  description := "RUBI 1.1.1.1 #6 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #9 for every function `u(x)` -/
def rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingFunctionFactor : CalculusRule := {rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting with
  id := "integration.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.var "m") (.var "p"))))]
  conditions := [.int (.var "m"), .ne (.var "m") (.int 0), .ne (.var "a") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["a", "m", "p"]
  description := "RUBI 1.1.1.1 #9 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #11 for every function `u(x)` -/
def rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor : CalculusRule := {rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "r"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p")))]
  conditions := [.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)), .int (.var "p")]
  independent := ["e", "m", "a", "r", "b", "s", "p"]
  description := "RUBI 1.1.1.1 #11 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #12 for every function `u(x)` -/
def rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor : CalculusRule := {rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "r"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p")))]
  conditions := [.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)), .int (.var "p")]
  independent := ["e", "m", "a", "r", "b", "s", "c", "t", "p"]
  description := "RUBI 1.1.1.1 #12 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #13 for every function `u(x)` -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor : CalculusRule := {rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.app2 .mul (.var "d") (.pow (.var "x") (.var "q")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "r"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p")))]
  conditions := [.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)), .int (.var "p")]
  independent := ["e", "m", "a", "r", "b", "s", "c", "t", "d", "q", "p"]
  description := "RUBI 1.1.1.1 #13 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #34 for every function `u(x)` -/
def rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingCorrectedFunctionFactor : CalculusRule := {rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingCorrected with
  id := "integration.rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingCorrectedFunctionFactor"
  body := .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))) (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "k"))) (.var "r"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.var "j") (.var "q"))) (.app2 .mul (.var "k") (.var "r")))))]
  conditions := []
  independent := ["a", "b", "c", "d", "i", "j", "k", "m", "p", "q", "r"]
  description := "RUBI 1.1.1.1 #34 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingCorrectedFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingCorrectedFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #34 for every function `u(x)` -/
def rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactor : CalculusRule := {rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting with
  id := "integration.rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))) (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "k"))) (.var "r"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "i") (.var "p"))) (.app2 .mul (.var "j") (.var "q"))) (.app2 .mul (.var "k") (.var "r")))))]
  conditions := []
  independent := ["a", "b", "c", "d", "i", "j", "k", "m", "p", "q", "r"]
  description := "RUBI 1.1.1.1 #34 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule034FunctionTimesFourXPowersRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #35 for every function `u(x)` -/
def rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingCorrectedFunctionFactor : CalculusRule := {rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingCorrected with
  id := "integration.rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingCorrectedFunctionFactor"
  body := .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.var "j") (.var "q")))))]
  conditions := []
  independent := ["a", "b", "c", "i", "j", "m", "p", "q"]
  description := "RUBI 1.1.1.1 #35 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingCorrectedFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingCorrectedFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #35 for every function `u(x)` -/
def rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactor : CalculusRule := {rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting with
  id := "integration.rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "i") (.var "p"))) (.app2 .mul (.var "j") (.var "q")))))]
  conditions := []
  independent := ["a", "b", "c", "i", "j", "m", "p", "q"]
  description := "RUBI 1.1.1.1 #35 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #37 for every function `u(x)` -/
def rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedFunctionFactor : CalculusRule where
  id := "integration.rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedFunctionFactor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:37"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p"))
  result := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "i") (.var "p"))) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .mul (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m")) (.pow (.app1 .abs (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "i") (.var "p")))))]
  conditions := [.nint (.var "p"), .ne (.var "a") (.int 0)]
  independent := ["a", "m", "b", "i", "p"]
  priority := 200030
  description := "RUBI 1.1.1.1 #37 for every function u(x)"
  provenance := Stated.Common.releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#37"

/-- The heads `rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #37 for every function `u(x)` -/
def rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCutsFunctionFactor : CalculusRule where
  id := "integration.rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCutsFunctionFactor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:37"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p"))
  result := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "i") (.var "p"))) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.var "i") (.var "p")))))]
  conditions := [.ne (.var "a") (.int 0), .ne (.var "m") (.int 0), .ne (.var "b") (.int 0), .ne (.var "i") (.int 0)]
  independent := ["a", "m", "b", "i", "p"]
  offCutComplex := [(.app2 .mul (.var "a") (.var "x"))]
  priority := 200030
  description := "RUBI 1.1.1.1 #37 for every function u(x)"
  provenance := Stated.Common.releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#37"

/-- The heads `rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCutsFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCutsFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #38 for every function `u(x)` -/
def rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingCorrectedFunctionFactor : CalculusRule := {rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingCorrected with
  id := "integration.rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingCorrectedFunctionFactor"
  body := .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.var "p"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "k"))) (.var "r"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .add (.app2 .mul (.var "k") (.var "r")) (.app2 .mul (.var "m") (.var "p"))) (.app2 .mul (.var "n") (.var "q")))))]
  conditions := []
  independent := ["a", "b", "c", "k", "m", "n", "p", "q", "r"]
  description := "RUBI 1.1.1.1 #38 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingCorrectedFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingCorrectedFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #38 for every function `u(x)` -/
def rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactor : CalculusRule := {rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting with
  id := "integration.rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.var "p"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "k"))) (.var "r"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.app2 .mul (.var "n") (.var "q"))) (.app2 .mul (.var "k") (.var "r")))))]
  conditions := []
  independent := ["a", "b", "c", "k", "m", "n", "p", "q", "r"]
  description := "RUBI 1.1.1.1 #38 for every function u(x)"}

/-- The heads `rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
