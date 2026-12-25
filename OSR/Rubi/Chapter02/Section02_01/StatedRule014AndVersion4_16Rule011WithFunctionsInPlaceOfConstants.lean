module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter02.Section02_01.StatedRules002To015
public import OSR.Rubi.Chapter02.Section02_01.StatedUnreleasedRule014AndVersion4_16Rule011

@[expose] public section

/-!
# Rubi section 2.1: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 2.1 #14 for all functions `v(x)` that can be written as RUBI says -/
def rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluatedFunctionVariables : CalculusRule := {rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluated with
  id := "integration.rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.fn "v" (.args [(.var "x")])))) (.var "n")))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.var "n")))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["c", "d", "m", "a", "b", "F", "g", "n", "p", "v0", "v1"]
  description := "RUBI 2.1 #14 for all functions v(x) that can be written as RUBI says"}

/-- The heads `rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi02_01Rule014LinearPowerTimesPowerOfBinomialInExpUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 2.1 #11 for all functions `u(x)` and `v(x)` that can be written as RUBI says, where `u0 + u1 x ≠ 0` -/
def rubi02_01Version4_16Rule011FunctionPowerTimesPowerOfBinomialInExpUnevaluatedFunctionVariables : CalculusRule := {rubi02_01Version4_16Rule011FunctionPowerTimesPowerOfBinomialInExpUnevaluated with
  id := "integration.rubi02_01Version4_16Rule011FunctionPowerTimesPowerOfBinomialInExpUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.fn "v" (.args [(.var "x")])))) (.var "n")))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "un")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.var "n")))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))), (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "un"))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args []),
    .or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 0))]
  excluded := [(.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]
  independent := ["m", "a", "b", "F", "g", "n", "p", "u0", "u1", "un", "v0", "v1"]
  description := "RUBI 2.1 #11 for all functions u(x) and v(x) that can be written as RUBI says, where u0 + u1 x is not 0"}

/-- The heads `rubi02_01Version4_16Rule011FunctionPowerTimesPowerOfBinomialInExpUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi02_01Version4_16Rule011FunctionPowerTimesPowerOfBinomialInExpUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
