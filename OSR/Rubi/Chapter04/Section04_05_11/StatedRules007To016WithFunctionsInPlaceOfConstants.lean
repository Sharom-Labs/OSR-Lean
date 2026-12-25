module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_05_11.StatedRules007To016

@[expose] public section

/-!
# Rubi section 4.5.11: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.5.11 #7 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi04_05_11Rule007PowerOfLinearInSecOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi04_05_11Rule007PowerOfLinearInSecOfBinomialUnevaluated with
  id := "integration.rubi04_05_11Rule007PowerOfLinearInSecOfBinomialUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.fn "u" (.args [(.var "x")]))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 4.5.11 #7 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi04_05_11Rule007PowerOfLinearInSecOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_05_11Rule007PowerOfLinearInSecOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.5.11 #8 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi04_05_11Rule008PowerOfLinearInCscOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi04_05_11Rule008PowerOfLinearInCscOfBinomialUnevaluated with
  id := "integration.rubi04_05_11Rule008PowerOfLinearInCscOfBinomialUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.fn "u" (.args [(.var "x")]))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 4.5.11 #8 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi04_05_11Rule008PowerOfLinearInCscOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_05_11Rule008PowerOfLinearInCscOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.5.11 #15 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi04_05_11Rule015XPowerTimesPowerOfLinearInSecOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi04_05_11Rule015XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated with
  id := "integration.rubi04_05_11Rule015XPowerTimesPowerOfLinearInSecOfBinomialUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.fn "u" (.args [(.var "x")]))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["e", "m", "a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 4.5.11 #15 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi04_05_11Rule015XPowerTimesPowerOfLinearInSecOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_05_11Rule015XPowerTimesPowerOfLinearInSecOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.5.11 #16 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi04_05_11Rule016XPowerTimesPowerOfLinearInCscOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi04_05_11Rule016XPowerTimesPowerOfLinearInCscOfBinomialUnevaluated with
  id := "integration.rubi04_05_11Rule016XPowerTimesPowerOfLinearInCscOfBinomialUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.fn "u" (.args [(.var "x")]))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["e", "m", "a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 4.5.11 #16 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi04_05_11Rule016XPowerTimesPowerOfLinearInCscOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_05_11Rule016XPowerTimesPowerOfLinearInCscOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
