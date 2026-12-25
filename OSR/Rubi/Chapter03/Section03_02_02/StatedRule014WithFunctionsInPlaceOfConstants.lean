module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules001To019

@[expose] public section

/-!
# Rubi section 3.2.2: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.2.2 #14 for all functions `w(x)`, `y(x)`, `u(x)`, and `v(x)` that can be written as RUBI says -/
def rubi03_02_02Rule014TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluatedFunctionVariables : CalculusRule := {rubi03_02_02Rule014TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated with
  id := "integration.rubi03_02_02Rule014TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.fn "w" (.args [(.var "x")])) (.var "m")) (.pow (.fn "y" (.args [(.var "x")])) (.var "q"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.var "n")))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "y0") (.app2 .mul (.var "y1") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "w" (.args [(.var "x")])), (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "y" (.args [(.var "x")])), (.app2 .add (.var "y0") (.app2 .mul (.var "y1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["m", "q", "A", "B", "e", "n", "p", "w0", "w1", "y0", "y1", "u0", "u1", "v0", "v1"]
  description := "RUBI 3.2.2 #14 for all functions w(x), y(x), u(x), and v(x) that can be written as RUBI says"}

/-- The heads `rubi03_02_02Rule014TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_02_02Rule014TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
