module

public import OSR.Heads.OffCutComplex
public import OSR.Rubi.Chapter02.Section02_03.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms

@[expose] public section

/-!
# Rubi section 2.3: the factor `u` is any function of `x`

In RUBI the factor `u` of these rules is any expression.  Here it is a function `u(x)`; the rules
that these ones generalize have a constant in its place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 2.3 #101 for every function `u(x)` -/
def rubi02_03Rule101FunctionTimesExpPowerRewritingFunctionFactor : CalculusRule := {rubi02_03Rule101FunctionTimesExpPowerRewriting with
  id := "integration.rubi02_03Rule101FunctionTimesExpPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.int (-1)) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n")))]
  conditions := [.int (.var "n"), .gt (.int 0) (.var "n"), .ne (.var "v1") (.int 0), .ne (.var "w1") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "F") (.int 1)]
  independent := ["a", "F", "v0", "v1", "b", "w0", "w1", "n"]
  description := "RUBI 2.3 #101 for every function u(x)"}

/-- The heads `rubi02_03Rule101FunctionTimesExpPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi02_03Rule101FunctionTimesExpPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 2.3 #102 for every function `u(x)` -/
def rubi02_03Rule102FunctionTimesExpPowerRewritingFunctionFactor : CalculusRule := {rubi02_03Rule102FunctionTimesExpPowerRewriting with
  id := "integration.rubi02_03Rule102FunctionTimesExpPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "G") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n")))]
  conditions := [.int (.var "n"), .gt (.int 0) (.var "n"), .ne (.var "v1") (.int 0), .ne (.var "w1") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "F") (.int 1), .ne (.var "G") (.int 1)]
  independent := ["a", "F", "v0", "v1", "b", "G", "w0", "w1", "n"]
  description := "RUBI 2.3 #102 for every function u(x)"}

/-- The heads `rubi02_03Rule102FunctionTimesExpPowerRewritingFunctionFactor` uses, with their registered meanings. -/
def rubi02_03Rule102FunctionTimesExpPowerRewritingFunctionFactor.heads : List HeadSemantics := []

/-- RUBI 2.3 #103 for every function `u(x)` -/
def rubi02_03Rule103FunctionTimesExpPowerRewritingFunctionFactor : CalculusRule := {rubi02_03Rule103FunctionTimesExpPowerRewriting with
  id := "integration.rubi02_03Rule103FunctionTimesExpPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.app2 .mul (.int (-1)) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n")))]
  conditions := [.nint (.var "n"), .ne (.var "v1") (.int 0), .ne (.var "w1") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "F") (.int 1), .or (.ne (.app2 .add (.var "w1") (.app2 .mul (.int (-1)) (.var "v1"))) (.int 0)) (.offCutComplex (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "w0") (.app2 .mul (.int (-1)) (.var "v0")))))))]
  independent := ["a", "F", "v0", "v1", "b", "w0", "w1", "n"]
  description := "RUBI 2.3 #103 for every function u(x)"}

/-- The heads `rubi02_03Rule103FunctionTimesExpPowerRewritingFunctionFactor` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule103FunctionTimesExpPowerRewritingFunctionFactor.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

/-- RUBI 2.3 #104 for every function `u(x)` -/
def rubi02_03Rule104FunctionTimesExpPowerRewritingFunctionFactor : CalculusRule := {rubi02_03Rule104FunctionTimesExpPowerRewriting with
  id := "integration.rubi02_03Rule104FunctionTimesExpPowerRewritingFunctionFactor"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "G") (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))))) (.var "n"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "n") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))) (.var "n")))]
  conditions := [.nint (.var "n"), .ne (.var "v1") (.int 0), .ne (.var "w1") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "F") (.int 1), .ne (.var "G") (.int 1), .or (.ne (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.var "w1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.var "v1"))) (.int 0)) (.offCutComplex (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .mul (.pow (.var "G") (.var "w0")) (.pow (.pow (.var "F") (.var "v0")) (.int (-1)))))))]
  independent := ["a", "F", "v0", "v1", "b", "G", "w0", "w1", "n"]
  description := "RUBI 2.3 #104 for every function u(x)"}

/-- The heads `rubi02_03Rule104FunctionTimesExpPowerRewritingFunctionFactor` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule104FunctionTimesExpPowerRewritingFunctionFactor.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

end OSR.Rubi
