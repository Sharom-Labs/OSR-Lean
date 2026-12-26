module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules003To022OfPowersOfSinOrCosOfBinomialInLinear
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules023To080
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules055To094OfPowerTimesPowersOfSinOrCosOfBinomial

@[expose] public section

/-!
# Rubi section 4.1.12: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.12 #21 for all functions `u(x)` that can be written as RUBI says -/
def rubi04_01_12Rule021PowerOfLinearInSinOfBinomialInLinearUnevaluatedFunctionVariables : CalculusRule := {rubi04_01_12Rule021PowerOfLinearInSinOfBinomialInLinearUnevaluated with
  id := "integration.rubi04_01_12Rule021PowerOfLinearInSinOfBinomialInLinearUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.fn "u" (.args [(.var "x")])) (.var "n"))))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args [])]
  independent := ["a", "b", "c", "d", "n", "p", "u0", "u1"]
  description := "RUBI 4.1.12 #21 for all functions u(x) that can be written as RUBI says"}

/-- The heads `rubi04_01_12Rule021PowerOfLinearInSinOfBinomialInLinearUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule021PowerOfLinearInSinOfBinomialInLinearUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.12 #22 for all functions `u(x)` that can be written as RUBI says -/
def rubi04_01_12Rule022PowerOfLinearInCosOfBinomialInLinearUnevaluatedFunctionVariables : CalculusRule := {rubi04_01_12Rule022PowerOfLinearInCosOfBinomialInLinearUnevaluated with
  id := "integration.rubi04_01_12Rule022PowerOfLinearInCosOfBinomialInLinearUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.fn "u" (.args [(.var "x")])) (.var "n"))))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args [])]
  independent := ["a", "b", "c", "d", "n", "p", "u0", "u1"]
  description := "RUBI 4.1.12 #22 for all functions u(x) that can be written as RUBI says"}

/-- The heads `rubi04_01_12Rule022PowerOfLinearInCosOfBinomialInLinearUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule022PowerOfLinearInCosOfBinomialInLinearUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.12 #23 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluated with
  id := "integration.rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.fn "u" (.args [(.var "x")]))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 4.1.12 #23 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule023PowerOfLinearInSinOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.12 #24 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluated with
  id := "integration.rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.fn "u" (.args [(.var "x")]))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 4.1.12 #24 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule024PowerOfLinearInCosOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.12 #79 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated with
  id := "integration.rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.fn "u" (.args [(.var "x")]))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["e", "m", "a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 4.1.12 #79 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule079XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.12 #80 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated with
  id := "integration.rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.fn "u" (.args [(.var "x")]))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["e", "m", "a", "b", "p", "u0", "u1", "un"]
  description := "RUBI 4.1.12 #80 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule080XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.12 #91 for all functions `v(x)` and `u(x)` that can be written as RUBI says -/
def rubi04_01_12Rule091LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluatedFunctionVariables : CalculusRule := {rubi04_01_12Rule091LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated with
  id := "integration.rubi04_01_12Rule091LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.fn "u" (.args [(.var "x")])) (.var "n"))))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args [])]
  independent := ["m", "a", "b", "c", "d", "n", "p", "v0", "v1", "u0", "u1"]
  description := "RUBI 4.1.12 #91 for all functions v(x) and u(x) that can be written as RUBI says"}

/-- The heads `rubi04_01_12Rule091LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule091LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.12 #92 for all functions `v(x)` and `u(x)` that can be written as RUBI says -/
def rubi04_01_12Rule092LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluatedFunctionVariables : CalculusRule := {rubi04_01_12Rule092LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated with
  id := "integration.rubi04_01_12Rule092LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.fn "u" (.args [(.var "x")])) (.var "n"))))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args [])]
  independent := ["m", "a", "b", "c", "d", "n", "p", "v0", "v1", "u0", "u1"]
  description := "RUBI 4.1.12 #92 for all functions v(x) and u(x) that can be written as RUBI says"}

/-- The heads `rubi04_01_12Rule092LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule092LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
