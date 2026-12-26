module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter02.Section02_03.StatedRules002To107AndUnreleasedRule094AndVersion4_16Rules002To003
public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To106AndUnreleasedRule107AndVersion4_16Rules004To030
public import OSR.Rubi.Chapter02.Section02_03.StatedRules032To105AndVersion4_16Rule028
public import OSR.Rubi.Chapter02.Section02_03.StatedRules036To051OfExpOfLinearInLinearOrQuadratic
public import OSR.Rubi.Chapter02.Section02_03.StatedRules053To076WithPowersOfLinearInExp
public import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms

@[expose] public section

/-!
# Rubi section 2.3: functions of `x` in place of constants

In RUBI some variables of these rules, such as `u` and `v`, are any expressions.  Here they are
functions of `x`; the rules that these ones generalize have constants in their place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 2.3 #83 for all functions `u(x)`, `v(x)`, and `z(x)` -/
def rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables : CalculusRule := {rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting with
  id := "integration.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "a") (.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "b") (.app1 .ln (.fn "z" (.args [(.var "x")])))))))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))))) (.pow (.fn "z" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app1 .ln (.var "F")))))]
  conditions := [.defined (.app1 .ln (.var "F"))]
  independent := ["F", "a", "b"]
  description := "RUBI 2.3 #83 for all functions u(x), v(x), and z(x)"}

/-- The heads `rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 2.3 #83 for all functions `u(x)`, `v(x)`, and `z(x)` -/
def rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables : CalculusRule := {rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting with
  id := "integration.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "a") (.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "b") (.app1 .ln (.fn "z" (.args [(.var "x")])))))))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))))) (.pow (.fn "z" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app1 .ln (.var "F")))))]
  conditions := [.defined (.app1 .ln (.var "F")), .defined (.app2 .root (.var "F") (.int 2)), .int (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app1 .ln (.var "F")))]
  independent := ["F", "a", "b"]
  description := "RUBI 2.3 #83 for all functions u(x), v(x), and z(x)"}

/-- The heads `rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables` uses, with their registered meanings. -/
def rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewritingIntegerExponentFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 2.3 #97 for all functions `u(x)` and `v(x)` -/
def rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingFunctionVariables : CalculusRule := {rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewriting with
  id := "integration.rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.fn "v" (.args [(.var "x")])))) (.var "n"))
  result := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.fn "v" (.args [(.var "x")])))) (.var "n")) (.pow (.pow (.var "F") (.app2 .mul (.var "n") (.fn "v" (.args [(.var "x")])))) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "n") (.fn "v" (.args [(.var "x")])))))]
  conditions := [.defined (.pow (.var "F") (.var "n"))]
  independent := ["a", "F", "n"]
  description := "RUBI 2.3 #97 for all functions u(x) and v(x)"}

/-- The heads `rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 2.3 #32 for all functions `v(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluated with
  id := "integration.rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.fn "v" (.args [(.var "x")])))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["e", "f", "m", "F", "v0", "v1", "vn"]
  description := "RUBI 2.3 #32 for all functions v(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule032LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 2.3 #34 for all functions `v(x)` that can be written as RUBI says -/
def rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluatedFunctionVariables : CalculusRule := {rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated with
  id := "integration.rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluatedFunctionVariables"
  body := .app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n"))))))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["F", "a", "b", "n", "v0", "v1"]
  description := "RUBI 2.3 #34 for all functions v(x) that can be written as RUBI says"}

/-- The heads `rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 2.3 #42 for all functions `v(x)` that can be written as RUBI says -/
def rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables : CalculusRule := {rubi02_03Rule042ExpOfQuadraticUnevaluated with
  id := "integration.rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables"
  body := .pow (.var "F") (.fn "v" (.args [(.var "x")]))
  result := .var "I1"
  integrals := [("I1", .pow (.var "F") (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["F", "v0", "v1", "v2"]
  description := "RUBI 2.3 #42 for all functions v(x) that can be written as RUBI says"}

/-- The heads `rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule042ExpOfQuadraticUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 2.3 #51 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables : CalculusRule := {rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluated with
  id := "integration.rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.var "F") (.fn "v" (.args [(.var "x")])))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["m", "F", "u0", "u1", "v0", "v1", "v2"]
  description := "RUBI 2.3 #51 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 2.3 #60 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluatedFunctionVariables : CalculusRule := {rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluated with
  id := "integration.rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.fn "v" (.args [(.var "x")])))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["G", "h", "a", "b", "F", "e", "p", "u0", "u1", "v0", "v1"]
  description := "RUBI 2.3 #60 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 2.3 #69 for all functions `u(x)`, `w(x)`, and `v(x)` that can be written as RUBI says -/
def rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluatedFunctionVariables : CalculusRule := {rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluated with
  id := "integration.rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.fn "u" (.args [(.var "x")])))) (.pow (.var "H") (.app2 .mul (.var "t") (.fn "w" (.args [(.var "x")]))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.fn "v" (.args [(.var "x")])))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "w" (.args [(.var "x")])), (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]) (.args [])]
  independent := ["G", "h", "H", "t", "a", "b", "F", "e", "p", "u0", "u1", "w0", "w1", "v0", "v1"]
  description := "RUBI 2.3 #69 for all functions u(x), w(x), and v(x) that can be written as RUBI says"}

/-- The heads `rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 2.3 #28 for all functions `u(x)` and `v(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables : CalculusRule := {rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluated with
  id := "integration.rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables"
  body := .app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.var "F") (.fn "v" (.args [(.var "x")])))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn"))))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["m", "F", "u0", "u1", "v0", "v1", "vn"]
  description := "RUBI 2.3 #28 for all functions u(x) and v(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi02_03Version4_16Rule028LinearPowerTimesExpOfBinomialUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 2.3 #30 for all functions `v(x)` that can be written as RUBI says, where `v0 + v1 x ≠ 0` -/
def rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables : CalculusRule := {rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluated with
  id := "integration.rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")])))))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "vn"))))))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .div (.int 0) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))), (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "vn"))]) (.args []),
    .or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 0))]
  excluded := [(.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]
  independent := ["F", "a", "b", "v0", "v1", "vn"]
  description := "RUBI 2.3 #30 for all functions v(x) that can be written as RUBI says, where v0 + v1 x is not 0"}

/-- The heads `rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi02_03Version4_16Rule030PolynomialTimesExpOfLinearInFunctionUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
