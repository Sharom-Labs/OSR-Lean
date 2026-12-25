module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_04_02.StatedRules013To016
public import OSR.Rubi.Chapter01.Section01_04_02.StatedRule017
public import OSR.Rubi.Chapter01.Section01_04_02.StatedRules005To029
public import OSR.Rubi.Chapter01.Section01_04_02.StatedRules011To012

@[expose] public section

/-!
# Rubi section 1.4.2: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.4.2 #5 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule005BinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule005BinomialPowerUnevaluated with
  id := "integration.rubi01_04_02Rule005BinomialPowerUnevaluatedFunctionVariables"
  body := .pow (.fn "u" (.args [(.var "x")])) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["p", "u0", "u1", "un"]
  description := "RUBI 1.4.2 #5 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule005BinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule005BinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #6 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluated with
  id := "integration.rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["c", "m", "p", "u0", "u1", "un"]
  description := "RUBI 1.4.2 #6 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #7 for all functions `u(x)` and `v(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule007TwoBinomialPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule007TwoBinomialPowersUnevaluated with
  id := "integration.rubi01_04_02Rule007TwoBinomialPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "p")) (.pow (.fn "v" (.args [(.var "x")])) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["p", "q", "u0", "u1", "un", "v0", "v1", "vn"]
  description := "RUBI 1.4.2 #7 for all functions u(x) and v(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule007TwoBinomialPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule007TwoBinomialPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #8 for all functions `u(x)` and `v(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluated with
  id := "integration.rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "v" (.args [(.var "x")])) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["e", "m", "p", "q", "u0", "u1", "un", "v0", "v1", "vn"]
  description := "RUBI 1.4.2 #8 for all functions u(x) and v(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #9 for all functions `u(x)`, `v(x)`, and `w(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule009ThreeBinomialPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule009ThreeBinomialPowersUnevaluated with
  id := "integration.rubi01_04_02Rule009ThreeBinomialPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "m")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p"))) (.pow (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.pow (.var "x") (.var "wn")))) (.var "q")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "w" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.pow (.var "x") (.var "wn"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["m", "p", "q", "u0", "u1", "un", "v0", "v1", "vn", "w0", "w1", "wn"]
  description := "RUBI 1.4.2 #9 for all functions u(x), v(x), and w(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule009ThreeBinomialPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule009ThreeBinomialPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #10 for all functions `u(x)`, `v(x)`, and `z(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluated with
  id := "integration.rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "v" (.args [(.var "x")])) (.var "q"))) (.pow (.fn "z" (.args [(.var "x")])) (.var "r"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q"))) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "r")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "z" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["g", "m", "p", "q", "r", "u0", "u1", "un", "v0", "v1", "vn", "z0", "z1", "zn"]
  description := "RUBI 1.4.2 #10 for all functions u(x), v(x), and z(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #11 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule011FunctionPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule011FunctionPowerUnevaluated with
  id := "integration.rubi01_04_02Rule011FunctionPowerUnevaluatedFunctionVariables"
  body := .pow (.fn "u" (.args [(.var "x")])) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["p", "u0", "uq", "u1", "un"]
  description := "RUBI 1.4.2 #11 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule011FunctionPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule011FunctionPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #12 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluated with
  id := "integration.rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["c", "m", "p", "u0", "uq", "u1", "un"]
  description := "RUBI 1.4.2 #12 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule012XPowerTimesFunctionPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #13 for all functions `u(x)` that can be written as RUBI says -/
def rubi01_04_02Rule013QuadraticPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule013QuadraticPowerUnevaluated with
  id := "integration.rubi01_04_02Rule013QuadraticPowerUnevaluatedFunctionVariables"
  body := .pow (.fn "u" (.args [(.var "x")])) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["p", "u0", "u1", "u2"]
  description := "RUBI 1.4.2 #13 for all functions u(x) that can be written as RUBI says"}

/-- The heads `rubi01_04_02Rule013QuadraticPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule013QuadraticPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #14 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["m", "p", "u0", "u1", "v0", "v1", "v2"]
  description := "RUBI 1.4.2 #14 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #15 for all functions `u(x)`, `v(x)`, and `w(x)` that can be written as RUBI says -/
def rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.var "w2") (.pow (.var "x") (.int 2)))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "w" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.var "w2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["m", "n", "p", "u0", "u1", "v0", "v1", "w0", "w1", "w2"]
  description := "RUBI 1.4.2 #15 for all functions u(x), v(x), and w(x) that can be written as RUBI says"}

/-- The heads `rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #16 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi01_04_02Rule016TwoQuadraticPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule016TwoQuadraticPowersUnevaluated with
  id := "integration.rubi01_04_02Rule016TwoQuadraticPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "p")) (.pow (.fn "v" (.args [(.var "x")])) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "q")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["p", "q", "u0", "u1", "u2", "v0", "v1", "v2"]
  description := "RUBI 1.4.2 #16 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi01_04_02Rule016TwoQuadraticPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule016TwoQuadraticPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #17 for all functions `z(x)`, `u(x)`, and `v(x)` that can be written as RUBI says -/
def rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluated with
  id := "integration.rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.fn "z" (.args [(.var "x")])) (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "v" (.args [(.var "x")])) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "q")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "z" (.args [(.var "x")])), (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["m", "p", "q", "z0", "z1", "u0", "u1", "u2", "v0", "v1", "v2"]
  description := "RUBI 1.4.2 #17 for all functions z(x), u(x), and v(x) that can be written as RUBI says"}

/-- The heads `rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #18 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule018TrinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule018TrinomialPowerUnevaluated with
  id := "integration.rubi01_04_02Rule018TrinomialPowerUnevaluatedFunctionVariables"
  body := .pow (.fn "u" (.args [(.var "x")])) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un")))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["p", "u0", "u1", "un", "u2"]
  description := "RUBI 1.4.2 #18 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule018TrinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule018TrinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #19 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluated with
  id := "integration.rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un")))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["d", "m", "p", "u0", "u1", "un", "u2"]
  description := "RUBI 1.4.2 #19 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #20 for all functions `u(x)` and `v(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluated with
  id := "integration.rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "q")) (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.var "v2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "vn"))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.var "v2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "vn")))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["q", "p", "u0", "u1", "un", "v0", "v1", "vn", "v2"]
  description := "RUBI 1.4.2 #20 for all functions u(x) and v(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #21 for all functions `u(x)` and `v(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule021TwoBinomialPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule021TwoBinomialPowersUnevaluated with
  id := "integration.rubi01_04_02Rule021TwoBinomialPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "q")) (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "q")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["q", "p", "u0", "u1", "un", "v0", "v1", "vn"]
  description := "RUBI 1.4.2 #21 for all functions u(x) and v(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule021TwoBinomialPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule021TwoBinomialPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #22 for all functions `z(x)` and `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluated with
  id := "integration.rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.fn "z" (.args [(.var "x")])) (.var "q"))) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "z" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un")))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["f", "m", "q", "p", "z0", "z1", "zn", "u0", "u1", "un", "u2"]
  description := "RUBI 1.4.2 #22 for all functions z(x) and u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #23 for all functions `z(x)` and `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluated with
  id := "integration.rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.fn "z" (.args [(.var "x")])) (.var "q"))) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "z" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["f", "m", "q", "p", "z0", "z1", "zn", "u0", "u1", "un"]
  description := "RUBI 1.4.2 #23 for all functions z(x) and u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #24 for all functions `z(x)` and `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluated with
  id := "integration.rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.fn "z" (.args [(.var "x")])) (.var "q"))) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "z" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un")))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["q", "p", "z0", "z1", "zn", "u0", "u1", "un", "u2"]
  description := "RUBI 1.4.2 #24 for all functions z(x) and u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #25 for all functions `z(x)` and `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluated with
  id := "integration.rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.fn "z" (.args [(.var "x")])) (.var "q"))) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "z" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["q", "p", "z0", "z1", "zn", "u0", "u1", "un"]
  description := "RUBI 1.4.2 #25 for all functions z(x) and u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #26 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule026PowerOfXPowerSumUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule026PowerOfXPowerSumUnevaluated with
  id := "integration.rubi01_04_02Rule026PowerOfXPowerSumUnevaluatedFunctionVariables"
  body := .pow (.fn "u" (.args [(.var "x")])) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq"))))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["p", "u0", "uq", "u1", "un", "u2"]
  description := "RUBI 1.4.2 #26 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule026PowerOfXPowerSumUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule026PowerOfXPowerSumUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #27 for all functions `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluated with
  id := "integration.rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq"))))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["d", "m", "p", "u0", "uq", "u1", "un", "u2"]
  description := "RUBI 1.4.2 #27 for all functions u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #28 for all functions `z(x)` and `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluated with
  id := "integration.rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluatedFunctionVariables"
  body := .app2 .mul (.fn "z" (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "z" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq"))))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["p", "z0", "z1", "zn", "u0", "uq", "u1", "un", "u2"]
  description := "RUBI 1.4.2 #28 for all functions z(x) and u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.4.2 #29 for all functions `z(x)` and `u(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluated with
  id := "integration.rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.fn "z" (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "z" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn"))))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq"))))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["f", "m", "p", "z0", "z1", "zn", "u0", "uq", "u1", "un", "u2"]
  description := "RUBI 1.4.2 #29 for all functions z(x) and u(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
