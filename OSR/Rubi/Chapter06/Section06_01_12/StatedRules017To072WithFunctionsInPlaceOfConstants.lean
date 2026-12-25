module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules017To072

@[expose] public section

/-!
# Rubi section 6.1.12: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.1.12 #17 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi06_01_12Rule017PowerOfLinearInSinhOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi06_01_12Rule017PowerOfLinearInSinhOfBinomialUnevaluated with
  id := "integration.rubi06_01_12Rule017PowerOfLinearInSinhOfBinomialUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.fn "u" (.args [(.var "x")]))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 6.1.12 #17 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi06_01_12Rule017PowerOfLinearInSinhOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule017PowerOfLinearInSinhOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.1.12 #18 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi06_01_12Rule018PowerOfLinearInCoshOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi06_01_12Rule018PowerOfLinearInCoshOfBinomialUnevaluated with
  id := "integration.rubi06_01_12Rule018PowerOfLinearInCoshOfBinomialUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.fn "u" (.args [(.var "x")]))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 6.1.12 #18 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi06_01_12Rule018PowerOfLinearInCoshOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule018PowerOfLinearInCoshOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.1.12 #71 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi06_01_12Rule071XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi06_01_12Rule071XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated with
  id := "integration.rubi06_01_12Rule071XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.fn "u" (.args [(.var "x")]))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["e", "m", "a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 6.1.12 #71 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi06_01_12Rule071XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule071XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.1.12 #72 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi06_01_12Rule072XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi06_01_12Rule072XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated with
  id := "integration.rubi06_01_12Rule072XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.fn "u" (.args [(.var "x")]))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["e", "m", "a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 6.1.12 #72 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi06_01_12Rule072XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule072XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
