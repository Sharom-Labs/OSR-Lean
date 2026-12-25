module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_05_10.StatedRules005To016

@[expose] public section

/-!
# Rubi section 4.5.10: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.5.10 #15 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi04_05_10Rule015LinearPowerTimesPowerOfLinearInSecUnevaluatedFunctionVariables : CalculusRule := {rubi04_05_10Rule015LinearPowerTimesPowerOfLinearInSecUnevaluated with
  id := "integration.rubi04_05_10Rule015LinearPowerTimesPowerOfLinearInSecUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.fn "v" (.args [(.var "x")]))))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["m", "a", "b", "n", "u0", "u1", "v0", "v1"]
  description := "RUBI 4.5.10 #15 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi04_05_10Rule015LinearPowerTimesPowerOfLinearInSecUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_05_10Rule015LinearPowerTimesPowerOfLinearInSecUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.5.10 #16 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi04_05_10Rule016LinearPowerTimesPowerOfLinearInCscUnevaluatedFunctionVariables : CalculusRule := {rubi04_05_10Rule016LinearPowerTimesPowerOfLinearInCscUnevaluated with
  id := "integration.rubi04_05_10Rule016LinearPowerTimesPowerOfLinearInCscUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.fn "v" (.args [(.var "x")]))))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["m", "a", "b", "n", "u0", "u1", "v0", "v1"]
  description := "RUBI 4.5.10 #16 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi04_05_10Rule016LinearPowerTimesPowerOfLinearInCscUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_05_10Rule016LinearPowerTimesPowerOfLinearInCscUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
