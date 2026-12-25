module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_04.StatedRules008To036

@[expose] public section

/-!
# Rubi section 3.4: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.4 #8 for all functions `v(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi03_04Rule008PowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi03_04Rule008PowerOfLinearInLogOfBinomialPowerUnevaluated with
  id := "integration.rubi03_04Rule008PowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.fn "v" (.args [(.var "x")])) (.var "p")))))) (.var "q")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["a", "b", "c", "p", "q", "v0", "v1", "vn"]
  description := "RUBI 3.4 #8 for all functions v(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi03_04Rule008PowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule008PowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.4 #16 for all functions `v(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi03_04Rule016XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi03_04Rule016XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated with
  id := "integration.rubi03_04Rule016XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.fn "v" (.args [(.var "x")])) (.var "p")))))) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["f", "m", "a", "b", "c", "p", "q", "v0", "v1", "vn"]
  description := "RUBI 3.4 #16 for all functions v(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi03_04Rule016XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule016XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.4 #20 for all functions `u(x)` and `v(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi03_04Rule020LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi03_04Rule020LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated with
  id := "integration.rubi03_04Rule020LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.fn "v" (.args [(.var "x")])) (.var "p")))))) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["r", "a", "b", "c", "p", "q", "u0", "u1", "v0", "v1", "vn"]
  description := "RUBI 3.4 #20 for all functions u(x) and v(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi03_04Rule020LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule020LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.4 #24 for all functions `u(x)` and `v(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi03_04Rule024XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi03_04Rule024XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated with
  id := "integration.rubi03_04Rule024XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.fn "v" (.args [(.var "x")])) (.var "p")))))) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["h", "m", "r", "a", "b", "c", "p", "q", "u0", "u1", "v0", "v1", "vn"]
  description := "RUBI 3.4 #24 for all functions u(x) and v(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi03_04Rule024XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule024XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.4 #29 for all functions `u(x)` and `v(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi03_04Rule029BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi03_04Rule029BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated with
  id := "integration.rubi03_04Rule029BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.fn "v" (.args [(.var "x")])) (.var "p")))))) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["r", "a", "b", "c", "p", "q", "u0", "u1", "un", "v0", "v1", "vn"]
  description := "RUBI 3.4 #29 for all functions u(x) and v(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi03_04Rule029BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule029BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.4 #36 for all functions `u(x)` and `v(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi03_04Rule036XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi03_04Rule036XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated with
  id := "integration.rubi03_04Rule036XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.fn "v" (.args [(.var "x")])) (.var "p")))))) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["h", "m", "r", "a", "b", "c", "p", "q", "u0", "u1", "un", "v0", "v1", "vn"]
  description := "RUBI 3.4 #36 for all functions u(x) and v(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi03_04Rule036XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule036XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
