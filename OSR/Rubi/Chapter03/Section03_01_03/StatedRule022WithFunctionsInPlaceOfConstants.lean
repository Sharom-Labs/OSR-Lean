module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRule022

@[expose] public section

/-!
# Rubi section 3.1.3: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.1.3 #22 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables : CalculusRule := {rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated with
  id := "integration.rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["q", "a", "b", "c", "n", "p", "u0", "u1", "un"]
  description := "RUBI 3.1.3 #22 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
