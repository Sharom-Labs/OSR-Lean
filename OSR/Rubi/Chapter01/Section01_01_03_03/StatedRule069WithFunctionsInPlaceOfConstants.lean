module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules020To070

@[expose] public section

/-!
# Rubi section 1.1.3.3: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.3.3 #69 for all functions `u(x)` and `v(x)` that can be written as RUBI says, where `c + d x ≠ 0` -/
def rubi01_01_03_03Rule069TwoFunctionPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_01_03_03Rule069TwoFunctionPowersUnevaluated with
  id := "integration.rubi01_01_03_03Rule069TwoFunctionPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "p")) (.pow (.fn "v" (.args [(.var "x")])) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))) (.var "q")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]) (.args []),
    .or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  independent := ["p", "q", "u0", "u1", "c", "d", "n", "v0", "v1"]
  description := "RUBI 1.1.3.3 #69 for all functions u(x) and v(x) that can be written as RUBI says, where c + d x is not 0"}

/-- The heads `rubi01_01_03_03Rule069TwoFunctionPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_03Rule069TwoFunctionPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
