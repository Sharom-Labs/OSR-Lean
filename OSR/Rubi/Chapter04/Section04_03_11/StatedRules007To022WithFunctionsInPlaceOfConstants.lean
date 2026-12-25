module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_03_11.StatedRules007To022

@[expose] public section

/-!
# Rubi section 4.3.11: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.3.11 #7 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi04_03_11Rule007PowerOfLinearInTanOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi04_03_11Rule007PowerOfLinearInTanOfBinomialUnevaluated with
  id := "integration.rubi04_03_11Rule007PowerOfLinearInTanOfBinomialUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.fn "u" (.args [(.var "x")]))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 4.3.11 #7 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi04_03_11Rule007PowerOfLinearInTanOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_03_11Rule007PowerOfLinearInTanOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.3.11 #8 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi04_03_11Rule008PowerOfLinearInCotOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi04_03_11Rule008PowerOfLinearInCotOfBinomialUnevaluated with
  id := "integration.rubi04_03_11Rule008PowerOfLinearInCotOfBinomialUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.fn "u" (.args [(.var "x")]))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 4.3.11 #8 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi04_03_11Rule008PowerOfLinearInCotOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_03_11Rule008PowerOfLinearInCotOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.3.11 #21 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi04_03_11Rule021XPowerTimesPowerOfLinearInTanOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi04_03_11Rule021XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated with
  id := "integration.rubi04_03_11Rule021XPowerTimesPowerOfLinearInTanOfBinomialUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.fn "u" (.args [(.var "x")]))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["e", "m", "a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 4.3.11 #21 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi04_03_11Rule021XPowerTimesPowerOfLinearInTanOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_03_11Rule021XPowerTimesPowerOfLinearInTanOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.3.11 #22 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi04_03_11Rule022XPowerTimesPowerOfLinearInCotOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi04_03_11Rule022XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated with
  id := "integration.rubi04_03_11Rule022XPowerTimesPowerOfLinearInCotOfBinomialUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.fn "u" (.args [(.var "x")]))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["e", "m", "a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 4.3.11 #22 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi04_03_11Rule022XPowerTimesPowerOfLinearInCotOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_03_11Rule022XPowerTimesPowerOfLinearInCotOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
