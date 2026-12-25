module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter06.Section06_01_10.StatedRules001To002

@[expose] public section

/-!
# Rubi section 6.1.10: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.1.10 #1 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi06_01_10Rule001LinearPowerTimesPowerOfLinearInSinhUnevaluatedFunctionVariables : CalculusRule := {rubi06_01_10Rule001LinearPowerTimesPowerOfLinearInSinhUnevaluated with
  id := "integration.rubi06_01_10Rule001LinearPowerTimesPowerOfLinearInSinhUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.fn "v" (.args [(.var "x")]))))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["m", "a", "b", "n", "u0", "u1", "v0", "v1"]
  description := "RUBI 6.1.10 #1 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi06_01_10Rule001LinearPowerTimesPowerOfLinearInSinhUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_01_10Rule001LinearPowerTimesPowerOfLinearInSinhUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.1.10 #2 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi06_01_10Rule002LinearPowerTimesPowerOfLinearInCoshUnevaluatedFunctionVariables : CalculusRule := {rubi06_01_10Rule002LinearPowerTimesPowerOfLinearInCoshUnevaluated with
  id := "integration.rubi06_01_10Rule002LinearPowerTimesPowerOfLinearInCoshUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.fn "v" (.args [(.var "x")]))))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["m", "a", "b", "n", "u0", "u1", "v0", "v1"]
  description := "RUBI 6.1.10 #2 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi06_01_10Rule002LinearPowerTimesPowerOfLinearInCoshUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_01_10Rule002LinearPowerTimesPowerOfLinearInCoshUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
