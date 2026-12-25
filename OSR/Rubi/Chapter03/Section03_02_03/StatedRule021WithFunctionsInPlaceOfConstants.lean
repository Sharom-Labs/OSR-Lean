module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRule021

@[expose] public section

/-!
# Rubi section 3.2.3: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.2.3 #21 for all functions `v(x)` and `w(x)` that can be written as RUBI says -/
def rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables : CalculusRule := {rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluated with
  id := "integration.rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "q"))) (.var "r")))) (.var "s"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "w" (.args [(.var "x")])), (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))]) (.args [])]
  independent := ["e", "f", "p", "q", "r", "s", "v0", "v1", "w0", "w1"]
  description := "RUBI 3.2.3 #21 for all functions v(x) and w(x) that can be written as RUBI says"}

/-- The heads `rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
