module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter06.Section06_01_13.StatedRules001To024

@[expose] public section

/-!
# Rubi section 6.1.13: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.1.13 #5 for all functions `v(x)` that can be written as RUBI says -/
def rubi06_01_13Rule005PowerOfSinhOfQuadraticUnevaluatedFunctionVariables : CalculusRule := {rubi06_01_13Rule005PowerOfSinhOfQuadraticUnevaluated with
  id := "integration.rubi06_01_13Rule005PowerOfSinhOfQuadraticUnevaluatedFunctionVariables"
  body := .pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "n")
  result := .var "I1"
  integrals := [("I1", .pow (.app1 .sinh (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))) (.var "n"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["n", "v0", "v1", "v2"]
  description := "RUBI 6.1.13 #5 for all functions v(x) that can be written as RUBI says"}

/-- The heads `rubi06_01_13Rule005PowerOfSinhOfQuadraticUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_01_13Rule005PowerOfSinhOfQuadraticUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.1.13 #6 for all functions `v(x)` that can be written as RUBI says -/
def rubi06_01_13Rule006PowerOfCoshOfQuadraticUnevaluatedFunctionVariables : CalculusRule := {rubi06_01_13Rule006PowerOfCoshOfQuadraticUnevaluated with
  id := "integration.rubi06_01_13Rule006PowerOfCoshOfQuadraticUnevaluatedFunctionVariables"
  body := .pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "n")
  result := .var "I1"
  integrals := [("I1", .pow (.app1 .cosh (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))) (.var "n"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["n", "v0", "v1", "v2"]
  description := "RUBI 6.1.13 #6 for all functions v(x) that can be written as RUBI says"}

/-- The heads `rubi06_01_13Rule006PowerOfCoshOfQuadraticUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_01_13Rule006PowerOfCoshOfQuadraticUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.1.13 #23 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi06_01_13Rule023LinearPowerTimesPowerOfSinhOfQuadraticUnevaluatedFunctionVariables : CalculusRule := {rubi06_01_13Rule023LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated with
  id := "integration.rubi06_01_13Rule023LinearPowerTimesPowerOfSinhOfQuadraticUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["m", "n", "u0", "u1", "v0", "v1", "v2"]
  description := "RUBI 6.1.13 #23 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi06_01_13Rule023LinearPowerTimesPowerOfSinhOfQuadraticUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_01_13Rule023LinearPowerTimesPowerOfSinhOfQuadraticUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.1.13 #24 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi06_01_13Rule024LinearPowerTimesPowerOfCoshOfQuadraticUnevaluatedFunctionVariables : CalculusRule := {rubi06_01_13Rule024LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated with
  id := "integration.rubi06_01_13Rule024LinearPowerTimesPowerOfCoshOfQuadraticUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["m", "n", "u0", "u1", "v0", "v1", "v2"]
  description := "RUBI 6.1.13 #24 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi06_01_13Rule024LinearPowerTimesPowerOfCoshOfQuadraticUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_01_13Rule024LinearPowerTimesPowerOfCoshOfQuadraticUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
