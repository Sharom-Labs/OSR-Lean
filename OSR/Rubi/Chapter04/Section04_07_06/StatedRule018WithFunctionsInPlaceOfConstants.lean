module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules018To028

@[expose] public section

/-!
# Rubi section 4.7.6: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.7.6 #18 for all functions `u(x)` and `w(x)` that can be written as RUBI says -/
def rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables : CalculusRule := {rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluated with
  id := "integration.rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "F" (.args [(.fn "w" (.args [(.var "x")]))])) (.var "n"))) (.pow (.fn "G" (.args [(.fn "w" (.args [(.var "x")]))])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.fn "F" (.args [(.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))])) (.var "n"))) (.pow (.fn "G" (.args [(.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))])) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "w" (.args [(.var "x")])), (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))]) (.args [])]
  independent := ["m", "n", "p", "u0", "u1", "w0", "w1"]
  description := "RUBI 4.7.6 #18 for all functions u(x) and w(x) that can be written as RUBI says"}

/-- The heads `rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
