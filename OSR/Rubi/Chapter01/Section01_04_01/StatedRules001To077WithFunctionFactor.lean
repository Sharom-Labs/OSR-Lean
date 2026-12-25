module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Rubi.Chapter01.Section01_04_01.StatedLocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.4.1: the factor `Fx` is any function of `x`

In RUBI the factor `Fx` of these rules is any expression.  Here it is a function `Fx(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.4.1 #1 for every function `u(x)` -/
def rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.var "p")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "x"))) (.var "p")))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0), .or (.int (.var "p")) (.gt (.var "a") (.int 0)), .or (.int (.var "p")) (.gt (.var "c") (.int 0)), .or (.int (.var "p")) (.nint (.var "n")), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "n") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["c", "d", "n", "a", "b", "p"]
  description := "RUBI 1.4.1 #1 for every function u(x)"}

/-- The heads `rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule001FunctionTimesLinearPowerTimesQuadraticBinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #2 for every function `u(x)` -/
def rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "p") (.var "q")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p")))]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .int (.var "p"), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0), .ne (.var "q") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  description := "RUBI 1.4.1 #2 for every function u(x)"}

/-- The heads `rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #5 for every function `Fx(x)` -/
def rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule005XPowerTimesBinomialPowerRewriting with
  id := "integration.rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p"))) (.fn "Fx" (.args [(.var "x")])))]
  conditions := [.int (.var "p"), .gt (.int 0) (.var "n"), .ne (.var "m") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["m", "a", "b", "n", "p"]
  description := "RUBI 1.4.1 #5 for every function Fx(x)"}

/-- The heads `rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule005XPowerTimesBinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #17 for every function `u(x)` -/
def rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "q")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "m") (.var "p")))) (.pow (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))) (.int (-1))))]
  conditions := [.eq (.var "q") (.app2 .mul (.int (-1)) (.var "n")), .int (.var "p"), .eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.int 0), .or (.nint (.var "m")) (.ge (.var "n") (.int 0)), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "m") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["a", "b", "n", "m", "c", "d", "q", "p"]
  description := "RUBI 1.4.1 #17 for every function u(x)"}

/-- The heads `rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule017FunctionTimesTwoBinomialPowersRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #18 for every function `u(x)` -/
def rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "j")))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (-1)) (.var "m"))))]
  conditions := [.eq (.var "j") (.app2 .mul (.int 2) (.var "n")), .eq (.var "p") (.app2 .mul (.int (-1)) (.var "m")), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0), .or (.int (.var "m")) (.gt (.var "a") (.int 0)), .or (.int (.var "m")) (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int (-1)))) (.int 0)), .ne (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int (-1)))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "j", "m", "n", "p"]
  description := "RUBI 1.4.1 #18 for every function u(x)"}

/-- The heads `rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #42 for every function `u(x)` -/
def rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewriting with
  id := "integration.rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))), .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0), .or (.int (.var "p")) (.gt (.var "a1") (.int 0)), .or (.int (.var "p")) (.gt (.var "a2") (.int 0))]
  independent := ["a1", "a2", "b1", "b2", "c", "d", "n", "non2", "p", "q"]
  description := "RUBI 1.4.1 #42 for every function u(x)"}

/-- The heads `rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule042FunctionTimesThreeBinomialPowersRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #43 for every function `u(x)` -/
def rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting with
  id := "integration.rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "e") (.pow (.var "x") (.var "n2")))) (.var "q"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "q")))]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))), .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0), .or (.int (.var "p")) (.gt (.var "a1") (.int 0)), .or (.int (.var "p")) (.gt (.var "a2") (.int 0))]
  independent := ["a1", "a2", "b1", "b2", "c", "d", "e", "n", "n2", "non2", "p", "q"]
  description := "RUBI 1.4.1 #43 for every function u(x)"}

/-- The heads `rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule043FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #48 for every function `u(x)` -/
def rubi01_04_01Rule048FunctionTimesLinearPowerRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule048FunctionTimesLinearPowerRewriting with
  id := "integration.rubi01_04_01Rule048FunctionTimesLinearPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "q"))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "p") (.var "q"))))]
  conditions := [.ne (.var "b") (.int 0)]
  independent := ["c", "d", "a", "b", "q", "p"]
  description := "RUBI 1.4.1 #48 for every function u(x)"}

/-- The heads `rubi01_04_01Rule048FunctionTimesLinearPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule048FunctionTimesLinearPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #49 for every function `u(x)` -/
def rubi01_04_01Rule049FunctionTimesLinearPowerRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule049FunctionTimesLinearPowerRewriting with
  id := "integration.rubi01_04_01Rule049FunctionTimesLinearPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.var "q"))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.var "q"))))]
  conditions := [.ne (.var "b") (.int 0)]
  independent := ["c", "d", "a", "b", "n", "q", "p"]
  description := "RUBI 1.4.1 #49 for every function u(x)"}

/-- The heads `rubi01_04_01Rule049FunctionTimesLinearPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule049FunctionTimesLinearPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #50 for every function `u(x)` -/
def rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting with
  id := "integration.rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "q"))))]
  conditions := [.ne (.var "n") (.int 0), .ne (.var "b") (.int 0)]
  independent := ["c", "a", "b", "n", "q", "p"]
  description := "RUBI 1.4.1 #50 for every function u(x)"}

/-- The heads `rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #51 for every function `u(x)` -/
def rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting with
  id := "integration.rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "p") (.var "q"))))]
  conditions := [.ne (.var "n") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  independent := ["c", "a", "b", "n", "q", "p"]
  description := "RUBI 1.4.1 #51 for every function u(x)"}

/-- The heads `rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #52 for every function `u(x)` -/
def rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting with
  id := "integration.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 2) (.var "q")))) (.var "p")))]
  conditions := [.int (.var "q"), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "q") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  description := "RUBI 1.4.1 #52 for every function u(x)"}

/-- The heads `rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #53 for every function `u(x)` -/
def rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting with
  id := "integration.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "d")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "q"))) (.var "p")))]
  conditions := [.int (.var "q"), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "q") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  description := "RUBI 1.4.1 #53 for every function u(x)"}

/-- The heads `rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #55 for every function `u(x)` -/
def rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting with
  id := "integration.rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "e")) (.pow (.var "x") (.var "n")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  description := "RUBI 1.4.1 #55 for every function u(x)"}

/-- The heads `rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #56 for every function `u(x)` -/
def rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting with
  id := "integration.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p"))
  integrals := [("I1", .fn "u" (.args [(.var "x")]))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  description := "RUBI 1.4.1 #56 for every function u(x)"}

/-- The heads `rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #57 for every function `u(x)` -/
def rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerateFunctionFactor : CalculusRule where
  id := "integration.rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerateFunctionFactor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:57"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")) (.int (-1))))]
  conditions := [.gt (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.int 0), .gt (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.pow (.var "b") (.int (-1))))) (.int 0), .or (.int (.var "p")) (.gt (.var "d") (.int 0)), .or (.int (.var "p")) (.ge (.var "c") (.int 0)), .or (.int (.var "p")) (.or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  priority := 2087
  description := "RUBI 1.4.1 #57 for every function u(x)"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#57", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerateFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerateFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #57 for every function `u(x)` -/
def rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCutsFunctionFactor : CalculusRule where
  id := "integration.rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCutsFunctionFactor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:57"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")) (.int (-1))))]
  conditions := [.gt (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.int 0), .gt (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.pow (.var "b") (.int (-1))))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "n") (.int 0), .or (.int (.var "p")) (.or (.gt (.pow (.var "d") (.int 2)) (.int 0)) (.gt (.int 0) (.pow (.var "d") (.int 2))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  offCutComplex := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))]
  priority := 2087
  description := "RUBI 1.4.1 #57 for every function u(x)"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#57", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCutsFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingAwayFromBranchCutsFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #66 for every function `u(x)` -/
def rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting with
  id := "integration.rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.var "p"))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p")))]
  conditions := []
  independent := ["a", "b", "c", "d", "n", "p"]
  description := "RUBI 1.4.1 #66 for every function u(x)"}

/-- The heads `rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #67 for every function `u(x)` -/
def rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting with
  id := "integration.rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "q")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "r"))))]
  conditions := [.ne (.var "n") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  independent := ["e", "a", "b", "n", "q", "c", "d", "r", "p"]
  description := "RUBI 1.4.1 #67 for every function u(x)"}

/-- The heads `rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #77 for every function `u(x)` -/
def rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactor : CalculusRule := {rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactor"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "s"))) (.var "q"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "q") (.var "s"))))]
  conditions := [.ne (.var "n") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]
  independent := ["e", "a", "b", "n", "r", "p", "f", "c", "d", "s", "q"]
  description := "RUBI 1.4.1 #77 for every function u(x)"}

/-- The heads `rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingFunctionFactor.heads : List HeadSemantics := []

end OSR.Rubi
