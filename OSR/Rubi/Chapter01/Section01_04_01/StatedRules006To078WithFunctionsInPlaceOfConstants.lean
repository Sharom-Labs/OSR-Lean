module

public import OSR.HeadSemantics
public import OSR.Heads.Comparison
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules006To080
public import OSR.Rubi.Chapter01.Section01_04_01.StatedLocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.4.1: functions of `x` in place of constants

In RUBI some variables of these rules, such as `u` and `v`, are any expressions.  Here they are
functions of `x`; the rules that these ones generalize have constants in their place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.4.1 #12 for all functions `u(x)` and `v(x)` -/
def rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables : CalculusRule := {rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting with
  id := "integration.rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")])))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "v" (.args [(.var "x")])))) (.var "n"))
  result := .app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "m")) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "v" (.args [(.var "x")])))) (.app2 .add (.var "m") (.var "n"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .int (.var "m"), .ne (.var "d") (.int 0)]
  independent := ["a", "b", "m", "c", "d", "n"]
  description := "RUBI 1.4.1 #12 for all functions u(x) and v(x)"}

/-- The heads `rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #13 for all functions `u(x)` and `v(x)` -/
def rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables : CalculusRule := {rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewriting with
  id := "integration.rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")])))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "v" (.args [(.var "x")])))) (.var "n"))
  result := .app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "m")) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "v" (.args [(.var "x")])))) (.app2 .add (.var "m") (.var "n"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .gt (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0)]
  independent := ["a", "b", "m", "c", "d", "n"]
  description := "RUBI 1.4.1 #13 for all functions u(x) and v(x)"}

/-- The heads `rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #14 for all functions `u(x)` and `v(x)` -/
def rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables : CalculusRule := {rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting with
  id := "integration.rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")])))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "v" (.args [(.var "x")])))) (.var "n"))
  result := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")])))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "v" (.args [(.var "x")])))) (.var "m")) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "v" (.args [(.var "x")])))) (.app2 .add (.var "m") (.var "n"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .nint (.var "n")]
  independent := ["a", "b", "m", "c", "d", "n"]
  description := "RUBI 1.4.1 #14 for all functions u(x) and v(x)"}

/-- The heads `rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #16 for all functions `u(x)` and `v(x)` -/
def rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables : CalculusRule := {rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting with
  id := "integration.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")])))) (.var "m"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.fn "v" (.args [(.var "x")])))) (.app2 .mul (.var "C") (.pow (.fn "v" (.args [(.var "x")])) (.int 2))))
  result := .app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")])))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.fn "v" (.args [(.var "x")])))))]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0), .ne (.var "b") (.int 0)]
  independent := ["a", "b", "m", "A", "B", "C"]
  description := "RUBI 1.4.1 #16 for all functions u(x) and v(x)"}

/-- The heads `rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #34 for all functions `v(x)` and `Fx(x)` -/
def rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables : CalculusRule := {rubi01_04_01Rule034TwoFunctionPowersRewriting with
  id := "integration.rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.var "n"))) (.fn "Fx" (.args [(.var "x")]))
  result := .app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.var "m")) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.app2 .add (.var "m") (.var "n"))) (.fn "Fx" (.args [(.var "x")])))]
  conditions := [.int (.var "m")]
  independent := ["m", "b", "n"]
  description := "RUBI 1.4.1 #34 for all functions v(x) and Fx(x)"}

/-- The heads `rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #35 for all functions `u(x)` and `v(x)` -/
def rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingFunctionVariables : CalculusRule := {rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting with
  id := "integration.rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.var "n"))
  result := .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.pow (.var "b") (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.app2 .root (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.int 2))) (.pow (.app2 .root (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.int 2)) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "m") (.var "n"))))]
  conditions := [.int (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))), .int (.app2 .add (.var "m") (.var "n"))]
  independent := ["a", "m", "b", "n"]
  description := "RUBI 1.4.1 #35 for all functions u(x) and v(x)"}

/-- The heads `rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #35 for all functions `u(x)` and `v(x)`
where `√(b v) / √(a v)` doesn't jump -/
def rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables : CalculusRule := {rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting with
  id := "integration.rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.var "n"))
  result := .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.pow (.var "b") (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.app2 .root (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.int 2))) (.pow (.app2 .root (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.int 2)) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "m") (.var "n"))))]
  conditions := [.int (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))), .int (.app2 .add (.var "m") (.var "n")), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.int 2)) (.int (-1))))]) (.args [])]
  independent := ["a", "m", "b", "n"]
  description := "RUBI 1.4.1 #35 for all functions u(x) and v(x)"}

/-- The heads `rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables` uses, with their registered
meanings. -/
noncomputable def rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads : List HeadSemantics :=
    [OSR.Heads.differentiable]

/-- RUBI 1.4.1 #37 for all functions `u(x)` and `v(x)` -/
def rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingFunctionVariables : CalculusRule := {rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting with
  id := "integration.rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.var "n"))
  result := .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.var "b") (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.app2 .root (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.int 2))) (.pow (.app2 .root (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.int 2)) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "m") (.var "n"))))]
  conditions := [.int (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))), .int (.app2 .add (.var "m") (.var "n"))]
  independent := ["a", "m", "b", "n"]
  description := "RUBI 1.4.1 #37 for all functions u(x) and v(x)"}

/-- The heads `rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #37 for all functions `u(x)` and `v(x)`
where `√(a v) / √(b v)` doesn't jump -/
def rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables : CalculusRule := {rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting with
  id := "integration.rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.var "n"))
  result := .app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.var "b") (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.app2 .root (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.int 2))) (.pow (.app2 .root (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.int 2)) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "m") (.var "n"))))]
  conditions := [.int (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))), .int (.app2 .add (.var "m") (.var "n")), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.int 2)) (.int (-1))))]) (.args [])]
  independent := ["a", "m", "b", "n"]
  description := "RUBI 1.4.1 #37 for all functions u(x) and v(x)"}

/-- The heads `rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables` uses, with their registered
meanings. -/
noncomputable def rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads : List HeadSemantics :=
    [OSR.Heads.differentiable]

/-- RUBI 1.4.1 #39 for all functions `u(x)` and `v(x)` -/
def rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables : CalculusRule := {rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting with
  id := "integration.rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.var "n"))
  result := .app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.var "n"))) (.pow (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.var "n")) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "m") (.var "n"))))]
  conditions := [.int (.app2 .add (.var "m") (.var "n"))]
  independent := ["a", "m", "b", "n"]
  description := "RUBI 1.4.1 #39 for all functions u(x) and v(x)"}

/-- The heads `rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 1.4.1 #6 for all functions `Px(x)` that can be written as RUBI says, where `a + b x ≠ 0` -/
def rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluated with
  id := "integration.rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.fn "Px" (.args [(.var "x")]))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "Px" (.args [(.var "x")])) (.app2 .div (.int 0) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))]) (.args []),
    .or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0))]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  independent := ["a", "b", "n"]
  description := "RUBI 1.4.1 #6 for all functions Px(x) that can be written as RUBI says, where a + b x is not 0"}

/-- The heads `rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.1 #78 for all functions `Px(x)` that can be written as RUBI says, where `a + b x^2 ≠ 0` -/
def rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.fn "Px" (.args [(.var "x")]))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "Px" (.args [(.var "x")])) (.app2 .div (.int 0) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))))), (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "n"))]) (.args []),
    .or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0))]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))]
  independent := ["a", "b", "n"]
  description := "RUBI 1.4.1 #78 for all functions Px(x) that can be written as RUBI says, where a + b x^2 is not 0"}

/-- The heads `rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
