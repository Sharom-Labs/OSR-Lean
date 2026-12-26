module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_03.StatedRule033
public import OSR.Rubi.Chapter03.Section03_03.StatedRules016To062AndUnreleasedRules055To060
public import OSR.Rubi.Chapter03.Section03_03.StatedRules042To057OfTwoFactorsOfLinearInLogOfLinear

@[expose] public section

/-!
# Rubi section 3.3: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.3 #33 for all functions `u(x)` and `v(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi03_03Rule033BinomialPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluatedFunctionVariables : CalculusRule := {rubi03_03Rule033BinomialPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated with
  id := "integration.rubi03_03Rule033BinomialPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["q", "a", "b", "c", "n", "p", "u0", "u1", "un", "v0", "v1"]
  description := "RUBI 3.3 #33 for all functions u(x) and v(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi03_03Rule033BinomialPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule033BinomialPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.3 #52 for all functions `v(x)` and `w(x)` that can be written as RUBI says -/
def rubi03_03Rule052TwoFactorsOfLogOfLinearOverXUnevaluatedFunctionVariables : CalculusRule := {rubi03_03Rule052TwoFactorsOfLogOfLinearOverXUnevaluated with
  id := "integration.rubi03_03Rule052TwoFactorsOfLogOfLinearOverXUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.pow (.var "x") (.int (-1)))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.app1 .ln (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))))) (.pow (.var "x") (.int (-1))))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "w" (.args [(.var "x")])), (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))]) (.args [])]
  independent := ["v0", "v1", "w0", "w1"]
  description := "RUBI 3.3 #52 for all functions v(x) and w(x) that can be written as RUBI says"}

/-- The heads `rubi03_03Rule052TwoFactorsOfLogOfLinearOverXUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule052TwoFactorsOfLogOfLinearOverXUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.3 #60 for all functions `v(x)` that can be written as RUBI says -/
def rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluatedFunctionVariables : CalculusRule := {rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated with
  id := "integration.rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["a", "b", "c", "n", "p", "v0", "v1"]
  description := "RUBI 3.3 #60 for all functions v(x) that can be written as RUBI says"}

/-- The heads `rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
