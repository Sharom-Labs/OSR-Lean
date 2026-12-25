module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter06.Section06_03_10.StatedRules001To002

@[expose] public section

/-!
# Rubi section 6.3.10: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.3.10 #1 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi06_03_10Rule001LinearPowerTimesPowerOfLinearInTanhUnevaluatedFunctionVariables : CalculusRule := {rubi06_03_10Rule001LinearPowerTimesPowerOfLinearInTanhUnevaluated with
  id := "integration.rubi06_03_10Rule001LinearPowerTimesPowerOfLinearInTanhUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.fn "v" (.args [(.var "x")]))))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["m", "a", "b", "n", "u0", "u1", "v0", "v1"]
  description := "RUBI 6.3.10 #1 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi06_03_10Rule001LinearPowerTimesPowerOfLinearInTanhUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_03_10Rule001LinearPowerTimesPowerOfLinearInTanhUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.3.10 #2 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi06_03_10Rule002LinearPowerTimesPowerOfLinearInCothUnevaluatedFunctionVariables : CalculusRule := {rubi06_03_10Rule002LinearPowerTimesPowerOfLinearInCothUnevaluated with
  id := "integration.rubi06_03_10Rule002LinearPowerTimesPowerOfLinearInCothUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.fn "v" (.args [(.var "x")]))))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["m", "a", "b", "n", "u0", "u1", "v0", "v1"]
  description := "RUBI 6.3.10 #2 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi06_03_10Rule002LinearPowerTimesPowerOfLinearInCothUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_03_10Rule002LinearPowerTimesPowerOfLinearInCothUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
