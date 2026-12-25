module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules036To052

@[expose] public section

/-!
# Rubi section 3.1.5: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.1.5 #45 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables : CalculusRule := {rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated with
  id := "integration.rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.fn "u" (.args [(.var "x")])) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["d", "r", "a", "b", "c", "n", "p", "u0", "u1", "un"]
  description := "RUBI 3.1.5 #45 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.1.5 #52 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables : CalculusRule := {rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated with
  id := "integration.rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.fn "u" (.args [(.var "x")])) (.var "r"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "r"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["g", "q", "d", "r", "a", "b", "c", "n", "p", "u0", "u1", "un"]
  description := "RUBI 3.1.5 #52 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
