module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028

@[expose] public section

/-!
# Rubi section 4.3.10: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.3.10 #27 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi04_03_10Rule027LinearPowerTimesPowerOfLinearInTanUnevaluatedFunctionVariables : CalculusRule := {rubi04_03_10Rule027LinearPowerTimesPowerOfLinearInTanUnevaluated with
  id := "integration.rubi04_03_10Rule027LinearPowerTimesPowerOfLinearInTanUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.fn "v" (.args [(.var "x")]))))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["m", "a", "b", "n", "u0", "u1", "v0", "v1"]
  description := "RUBI 4.3.10 #27 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi04_03_10Rule027LinearPowerTimesPowerOfLinearInTanUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_03_10Rule027LinearPowerTimesPowerOfLinearInTanUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.3.10 #28 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi04_03_10Rule028LinearPowerTimesPowerOfLinearInCotUnevaluatedFunctionVariables : CalculusRule := {rubi04_03_10Rule028LinearPowerTimesPowerOfLinearInCotUnevaluated with
  id := "integration.rubi04_03_10Rule028LinearPowerTimesPowerOfLinearInCotUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.fn "v" (.args [(.var "x")]))))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["m", "a", "b", "n", "u0", "u1", "v0", "v1"]
  description := "RUBI 4.3.10 #28 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi04_03_10Rule028LinearPowerTimesPowerOfLinearInCotUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_03_10Rule028LinearPowerTimesPowerOfLinearInCotUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
