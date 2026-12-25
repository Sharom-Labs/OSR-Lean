module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter06.Section06_05_11.StatedRules007To016

@[expose] public section

/-!
# Rubi section 6.5.11: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.5.11 #7 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluated with
  id := "integration.rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.fn "u" (.args [(.var "x")]))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 6.5.11 #7 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_05_11Rule007PowerOfLinearInSechOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.5.11 #8 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluated with
  id := "integration.rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.fn "u" (.args [(.var "x")]))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 6.5.11 #8 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_05_11Rule008PowerOfLinearInCschOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.5.11 #15 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluated with
  id := "integration.rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.fn "u" (.args [(.var "x")]))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["e", "m", "a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 6.5.11 #15 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_05_11Rule015XPowerTimesPowerOfLinearInSechOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.5.11 #16 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluated with
  id := "integration.rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.fn "u" (.args [(.var "x")]))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["e", "m", "a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 6.5.11 #16 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_05_11Rule016XPowerTimesPowerOfLinearInCschOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
