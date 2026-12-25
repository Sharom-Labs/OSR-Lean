module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_01_13.StatedRules001To028

@[expose] public section

/-!
# Rubi section 4.1.13: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.13 #9 for all functions `v(x)` that can be written as RUBI says -/
def rubi04_01_13Rule009PowerOfSinOfQuadraticUnevaluatedFunctionVariables : CalculusRule := {rubi04_01_13Rule009PowerOfSinOfQuadraticUnevaluated with
  id := "integration.rubi04_01_13Rule009PowerOfSinOfQuadraticUnevaluatedFunctionVariables"
  body := .pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "n")
  result := .var "I1"
  integrals := [("I1", .pow (.app1 .sin (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))) (.var "n"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["n", "v0", "v1", "v2"]
  description := "RUBI 4.1.13 #9 for all functions v(x) that can be written as RUBI says"}

/-- The heads `rubi04_01_13Rule009PowerOfSinOfQuadraticUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_01_13Rule009PowerOfSinOfQuadraticUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.13 #10 for all functions `v(x)` that can be written as RUBI says -/
def rubi04_01_13Rule010PowerOfCosOfQuadraticUnevaluatedFunctionVariables : CalculusRule := {rubi04_01_13Rule010PowerOfCosOfQuadraticUnevaluated with
  id := "integration.rubi04_01_13Rule010PowerOfCosOfQuadraticUnevaluatedFunctionVariables"
  body := .pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "n")
  result := .var "I1"
  integrals := [("I1", .pow (.app1 .cos (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))) (.var "n"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["n", "v0", "v1", "v2"]
  description := "RUBI 4.1.13 #10 for all functions v(x) that can be written as RUBI says"}

/-- The heads `rubi04_01_13Rule010PowerOfCosOfQuadraticUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_01_13Rule010PowerOfCosOfQuadraticUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.13 #27 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi04_01_13Rule027LinearPowerTimesPowerOfSinOfQuadraticUnevaluatedFunctionVariables : CalculusRule := {rubi04_01_13Rule027LinearPowerTimesPowerOfSinOfQuadraticUnevaluated with
  id := "integration.rubi04_01_13Rule027LinearPowerTimesPowerOfSinOfQuadraticUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["m", "n", "u0", "u1", "v0", "v1", "v2"]
  description := "RUBI 4.1.13 #27 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi04_01_13Rule027LinearPowerTimesPowerOfSinOfQuadraticUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_01_13Rule027LinearPowerTimesPowerOfSinOfQuadraticUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.13 #28 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi04_01_13Rule028LinearPowerTimesPowerOfCosOfQuadraticUnevaluatedFunctionVariables : CalculusRule := {rubi04_01_13Rule028LinearPowerTimesPowerOfCosOfQuadraticUnevaluated with
  id := "integration.rubi04_01_13Rule028LinearPowerTimesPowerOfCosOfQuadraticUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["m", "n", "u0", "u1", "v0", "v1", "v2"]
  description := "RUBI 4.1.13 #28 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi04_01_13Rule028LinearPowerTimesPowerOfCosOfQuadraticUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_01_13Rule028LinearPowerTimesPowerOfCosOfQuadraticUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
