module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025

@[expose] public section

/-!
# Rubi section 3.2.1: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.2.1 #6 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi03_02_01Rule006PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluatedFunctionVariables : CalculusRule := {rubi03_02_01Rule006PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated with
  id := "integration.rubi03_02_01Rule006PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.var "n")))))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["A", "B", "e", "n", "p", "u0", "u1", "v0", "v1"]
  description := "RUBI 3.2.1 #6 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi03_02_01Rule006PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_02_01Rule006PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.2.1 #24 for all functions `w(x)`, `u(x)`, and `v(x)` that can be written as RUBI says -/
def rubi03_02_01Rule024LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluatedFunctionVariables : CalculusRule := {rubi03_02_01Rule024LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated with
  id := "integration.rubi03_02_01Rule024LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "w" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.var "n")))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "w" (.args [(.var "x")])), (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["m", "A", "B", "e", "n", "p", "w0", "w1", "u0", "u1", "v0", "v1"]
  description := "RUBI 3.2.1 #24 for all functions w(x), u(x), and v(x) that can be written as RUBI says"}

/-- The heads `rubi03_02_01Rule024LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_02_01Rule024LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
