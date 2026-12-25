module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To050AndVersion4_16Rules001To042

@[expose] public section

/-!
# Rubi section 1.1.1.4: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.1.4 #47 for all functions `u(x)` that can be written as RUBI says -/
def rubi01_01_01_04Rule047LinearPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_01_01_04Rule047LinearPowerUnevaluated with
  id := "integration.rubi01_01_01_04Rule047LinearPowerUnevaluatedFunctionVariables"
  body := .pow (.fn "u" (.args [(.var "x")])) (.var "m")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args [])]
  independent := ["m", "u0", "u1"]
  description := "RUBI 1.1.1.4 #47 for all functions u(x) that can be written as RUBI says"}

/-- The heads `rubi01_01_01_04Rule047LinearPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_04Rule047LinearPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.1.4 #48 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi01_01_01_04Rule048TwoLinearPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_01_01_04Rule048TwoLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_04Rule048TwoLinearPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["m", "n", "u0", "u1", "v0", "v1"]
  description := "RUBI 1.1.1.4 #48 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi01_01_01_04Rule048TwoLinearPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_04Rule048TwoLinearPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.1.4 #49 for all functions `u(x)`, `v(x)`, and `w(x)` that can be written as RUBI says -/
def rubi01_01_01_04Rule049ThreeLinearPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_01_01_04Rule049ThreeLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_04Rule049ThreeLinearPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "w" (.args [(.var "x")])), (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))]) (.args [])]
  independent := ["m", "n", "p", "u0", "u1", "v0", "v1", "w0", "w1"]
  description := "RUBI 1.1.1.4 #49 for all functions u(x), v(x), and w(x) that can be written as RUBI says"}

/-- The heads `rubi01_01_01_04Rule049ThreeLinearPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_04Rule049ThreeLinearPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.1.4 #50 for all functions `u(x)`, `v(x)`, `w(x)`, and `z(x)` that can be written as RUBI says -/
def rubi01_01_01_04Rule050FourLinearPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_01_01_04Rule050FourLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_04Rule050FourLinearPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "z" (.args [(.var "x")])) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.var "x"))) (.var "q")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "w" (.args [(.var "x")])), (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "z" (.args [(.var "x")])), (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.var "x")))]) (.args [])]
  independent := ["m", "n", "p", "q", "u0", "u1", "v0", "v1", "w0", "w1", "z0", "z1"]
  description := "RUBI 1.1.1.4 #50 for all functions u(x), v(x), w(x), and z(x) that can be written as RUBI says"}

/-- The heads `rubi01_01_01_04Rule050FourLinearPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_04Rule050FourLinearPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
