module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules002To003
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules001To018

@[expose] public section

/-!
# Rubi section 1.3.3: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.3.3 #1 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluated with
  id := "integration.rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["c", "m", "p", "u0", "u1", "un"]
  description := "RUBI 1.3.3 #1 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule001XPowerTimesPolynomialTimesBinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.3.3 #2 for all functions `u(x)` that can be written as RUBI says -/
def rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["p", "u0", "u1", "u2"]
  description := "RUBI 1.3.3 #2 for all functions u(x) that can be written as RUBI says"}

/-- The heads `rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule002PolynomialTimesQuadraticPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.3.3 #3 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["m", "p", "u0", "u1", "v0", "v1", "v2"]
  description := "RUBI 1.3.3 #3 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule003LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.3.3 #4 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluated with
  id := "integration.rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un")))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["p", "u0", "u1", "un", "u2"]
  description := "RUBI 1.3.3 #4 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule004PolynomialTimesTrinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.3.3 #5 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluated with
  id := "integration.rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un")))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["d", "m", "p", "u0", "u1", "un", "u2"]
  description := "RUBI 1.3.3 #5 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule005XPowerTimesPolynomialTimesTrinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
