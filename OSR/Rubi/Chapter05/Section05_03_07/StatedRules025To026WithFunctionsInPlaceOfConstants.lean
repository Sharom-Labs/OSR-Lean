module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064

@[expose] public section

/-!
# Rubi section 5.3.7: functions of `x` in place of constants

In RUBI some variables of these rules, such as `u` and `v`, are any expressions.  Here they are
functions of `x`; the rules that these ones generalize have constants in their place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 5.3.7 #25 for all functions `u(x)` and `v(x)` -/
def rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables : CalculusRule := {rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansion with
  id := "integration.rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "s") (.app2 .root (.app2 .add (.pow (.fn "v" (.args [(.var "x")])) (.int 2)) (.int 1)) (.int 2)))))
  result := .app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.var "s")) (.pow (.int 4) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2"))
  integrals := [("I1", .fn "u" (.args [(.var "x")])), ("I2", .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.fn "v" (.args [(.var "x")]))))]
  conditions := [.eq (.pow (.var "s") (.int 2)) (.int 1)]
  independent := ["s"]
  description := "RUBI 5.3.7 #25 for all functions u(x) and v(x)"}

/-- The heads `rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables` uses, with their registered meanings. -/
def rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 5.3.7 #26 for all functions `u(x)` and `v(x)` -/
def rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables : CalculusRule := {rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansion with
  id := "integration.rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.pow (.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "s") (.app2 .root (.app2 .add (.pow (.fn "v" (.args [(.var "x")])) (.int 2)) (.int 1)) (.int 2)))) (.int (-1))))
  result := .app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.var "s")) (.pow (.int 4) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2"))
  integrals := [("I1", .fn "u" (.args [(.var "x")])), ("I2", .app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .arctan (.fn "v" (.args [(.var "x")]))))]
  conditions := [.eq (.pow (.var "s") (.int 2)) (.int 1)]
  independent := ["s"]
  description := "RUBI 5.3.7 #26 for all functions u(x) and v(x)"}

/-- The heads `rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables` uses, with their registered meanings. -/
def rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables.heads : List HeadSemantics := []

end OSR.Rubi
