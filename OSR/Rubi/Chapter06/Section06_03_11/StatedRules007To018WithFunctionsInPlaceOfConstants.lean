module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter06.Section06_03_11.StatedRules003To018

@[expose] public section

/-!
# Rubi section 6.3.11: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.3.11 #7 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi06_03_11Rule007PowerOfLinearInTanhOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi06_03_11Rule007PowerOfLinearInTanhOfBinomialUnevaluated with
  id := "integration.rubi06_03_11Rule007PowerOfLinearInTanhOfBinomialUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.fn "u" (.args [(.var "x")]))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 6.3.11 #7 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi06_03_11Rule007PowerOfLinearInTanhOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_03_11Rule007PowerOfLinearInTanhOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.3.11 #8 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi06_03_11Rule008PowerOfLinearInCothOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi06_03_11Rule008PowerOfLinearInCothOfBinomialUnevaluated with
  id := "integration.rubi06_03_11Rule008PowerOfLinearInCothOfBinomialUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.fn "u" (.args [(.var "x")]))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 6.3.11 #8 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi06_03_11Rule008PowerOfLinearInCothOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_03_11Rule008PowerOfLinearInCothOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.3.11 #17 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi06_03_11Rule017XPowerTimesPowerOfLinearInTanhOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi06_03_11Rule017XPowerTimesPowerOfLinearInTanhOfBinomialUnevaluated with
  id := "integration.rubi06_03_11Rule017XPowerTimesPowerOfLinearInTanhOfBinomialUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.fn "u" (.args [(.var "x")]))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["e", "m", "a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 6.3.11 #17 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi06_03_11Rule017XPowerTimesPowerOfLinearInTanhOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_03_11Rule017XPowerTimesPowerOfLinearInTanhOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.3.11 #18 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi06_03_11Rule018XPowerTimesPowerOfLinearInCothOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi06_03_11Rule018XPowerTimesPowerOfLinearInCothOfBinomialUnevaluated with
  id := "integration.rubi06_03_11Rule018XPowerTimesPowerOfLinearInCothOfBinomialUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.fn "u" (.args [(.var "x")]))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["e", "m", "a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 6.3.11 #18 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi06_03_11Rule018XPowerTimesPowerOfLinearInCothOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_03_11Rule018XPowerTimesPowerOfLinearInCothOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
