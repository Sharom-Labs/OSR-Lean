module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_03_04Version4_16.StatedVersion4_16Rule041

@[expose] public section

/-!
# Rubi section 1.3.4: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.3.4 #41 for all functions `z(x)`, `u(x)`, and `v(x)` that can be written as RUBI says -/
def rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluated with
  id := "integration.rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.fn "z" (.args [(.var "x")])) (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "v" (.args [(.var "x")])) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "q")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "z" (.args [(.var "x")])), (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["m", "p", "q", "z0", "z1", "u0", "u1", "u2", "v0", "v1", "v2"]
  description := "RUBI 1.3.4 #41 for all functions z(x), u(x), and v(x) that can be written as RUBI says"}

/-- The heads `rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
