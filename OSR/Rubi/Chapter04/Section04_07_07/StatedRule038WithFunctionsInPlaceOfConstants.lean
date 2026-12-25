module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules038To047

@[expose] public section

/-!
# Rubi section 4.7.7: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.7.7 #38 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables : CalculusRule := {rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluated with
  id := "integration.rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.fn "u" (.args [(.var "x")])))) (.pow (.fn "G" (.args [(.fn "v" (.args [(.var "x")]))])) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.fn "G" (.args [(.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))])) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["F", "c", "n", "u0", "u1", "v0", "v1"]
  description := "RUBI 4.7.7 #38 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
