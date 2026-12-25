module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter06.Section06_05_10.StatedRules001To002

@[expose] public section

/-!
# Rubi section 6.5.10: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.5.10 #1 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluatedFunctionVariables : CalculusRule := {rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluated with
  id := "integration.rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app1 .sech (.fn "v" (.args [(.var "x")]))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["m", "n", "u0", "u1", "v0", "v1"]
  description := "RUBI 6.5.10 #1 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.5.10 #2 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluatedFunctionVariables : CalculusRule := {rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluated with
  id := "integration.rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app1 .csch (.fn "v" (.args [(.var "x")]))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["m", "n", "u0", "u1", "v0", "v1"]
  description := "RUBI 6.5.10 #2 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
