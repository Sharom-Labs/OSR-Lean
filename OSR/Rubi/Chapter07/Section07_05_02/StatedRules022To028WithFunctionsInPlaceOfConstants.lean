module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules001To032

@[expose] public section

/-!
# Rubi section 7.5.2: functions of `x` in place of constants

In RUBI some variables of these rules, such as `u` and `v`, are any expressions.  Here they are
functions of `x`; the rules that these ones generalize have constants in their place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.5.2 #22 for all functions `u(x)` -/
def rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingFunctionVariables : CalculusRule := {rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting with
  id := "integration.rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingFunctionVariables"
  body := .app1 .exp (.app2 .mul (.var "n") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))
  integrals := [("I1", .pow (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")]))) (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")]))) (.int (-1)))) (.int 2)))) (.var "n"))]
  independent := ["n"]
  description := "RUBI 7.5.2 #22 for all functions u(x)"}

/-- The heads `rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #23 for all functions `u(x)` -/
def rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingFunctionVariables : CalculusRule := {rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting with
  id := "integration.rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingFunctionVariables"
  body := .app1 .exp (.app2 .mul (.var "n") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))
  integrals := [("I1", .pow (.app2 .add (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int (-1))))) (.int 2))) (.var "n"))]
  independent := ["n"]
  description := "RUBI 7.5.2 #23 for all functions u(x)"}

/-- The heads `rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #27 for all functions `u(x)` -/
def rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingFunctionVariables : CalculusRule := {rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting with
  id := "integration.rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")]))) (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")]))) (.int (-1)))) (.int 2)))) (.var "n")))]
  independent := ["m", "n"]
  description := "RUBI 7.5.2 #27 for all functions u(x)"}

/-- The heads `rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 7.5.2 #28 for all functions `u(x)` -/
def rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingFunctionVariables : CalculusRule := {rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting with
  id := "integration.rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int (-1))))) (.int 2))) (.var "n")))]
  independent := ["m", "n"]
  description := "RUBI 7.5.2 #28 for all functions u(x)"}

/-- The heads `rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

end OSR.Rubi
