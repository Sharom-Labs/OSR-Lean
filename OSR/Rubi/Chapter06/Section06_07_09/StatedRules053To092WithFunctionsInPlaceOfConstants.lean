module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules021To071
public import OSR.Toolkit.MiscellaneousHyperbolic

@[expose] public section

/-!
# Rubi section 6.7.9: functions of `x` in place of constants

In RUBI some variables of these rules, such as `u` and `v`, are any expressions.  Here they are
functions of `x`; the rules that these ones generalize have constants in their place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.7.9 #55 for all functions `u(x)` and `v(x)` -/
def rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables : CalculusRule := {Toolkit.ruleProductOfSinhPowersToDoubleAngle with
  id := "integration.rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.app2 .add (.var "p") (.var "q"))))]
  conditions := []
  independent := ["p", "q"]
  description := "RUBI 6.7.9 #55 for all functions u(x) and v(x)"}

/-- The heads `rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #56 for all functions `u(x)` and `v(x)` -/
def rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables : CalculusRule := {Toolkit.ruleProductOfCoshPowersToDoubleAngle with
  id := "integration.rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.app2 .add (.var "p") (.var "q"))))]
  conditions := []
  independent := ["p", "q"]
  description := "RUBI 6.7.9 #56 for all functions u(x) and v(x)"}

/-- The heads `rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #61 for all functions `u(x)` and `v(x)` -/
def rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables : CalculusRule := {Toolkit.ruleSinhTimesCoshPowersToSinhDoubleAngle with
  id := "integration.rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "p"))
  result := .app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.int 2) (.var "p")) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sinh (.app2 .mul (.int 2) (.fn "v" (.args [(.var "x")])))) (.var "p")))]
  conditions := [.int (.var "p")]
  independent := ["p"]
  description := "RUBI 6.7.9 #61 for all functions u(x) and v(x)"}

/-- The heads `rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #84 for all functions `v(x)` -/
def rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewritingFunctionVariables : CalculusRule := {Toolkit.ruleSechPowerOverPowerOfCombination with
  id := "integration.rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.pow (.app1 .sech (.fn "v" (.args [(.var "x")]))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.fn "v" (.args [(.var "x")]))))) (.var "n"))
  integrals := [("I1", .pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cosh (.fn "v" (.args [(.var "x")])))) (.app2 .mul (.var "b") (.app1 .sinh (.fn "v" (.args [(.var "x")]))))) (.var "n"))]
  conditions := [.int (.var "m"), .eq (.app2 .add (.var "m") (.var "n")) (.int 0)]
  independent := ["m", "a", "b", "n"]
  description := "RUBI 6.7.9 #84 for all functions v(x)"}

/-- The heads `rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #85 for all functions `v(x)` -/
def rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewritingFunctionVariables : CalculusRule := {Toolkit.ruleCschPowerOverPowerOfCombination with
  id := "integration.rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.pow (.app1 .csch (.fn "v" (.args [(.var "x")]))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.fn "v" (.args [(.var "x")]))))) (.var "n"))
  integrals := [("I1", .pow (.app2 .add (.app2 .mul (.var "b") (.app1 .cosh (.fn "v" (.args [(.var "x")])))) (.app2 .mul (.var "a") (.app1 .sinh (.fn "v" (.args [(.var "x")]))))) (.var "n"))]
  conditions := [.int (.var "m"), .eq (.app2 .add (.var "m") (.var "n")) (.int 0)]
  independent := ["m", "a", "b", "n"]
  description := "RUBI 6.7.9 #85 for all functions v(x)"}

/-- The heads `rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #92 for all functions `u(x)` and `v(x)` -/
def rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingFunctionVariables : CalculusRule := {Toolkit.ruleCoshSinhCombinationPowerToExponential with
  id := "integration.rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cosh (.fn "v" (.args [(.var "x")])))) (.app2 .mul (.var "b") (.app1 .sinh (.fn "v" (.args [(.var "x")]))))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.app1 .exp (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.fn "v" (.args [(.var "x")]))))) (.var "n")))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "b") (.int 0)]
  independent := ["a", "b", "n"]
  description := "RUBI 6.7.9 #92 for all functions u(x) and v(x)"}

/-- The heads `rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 6.7.9 #53 for all functions `u(x)` that can be written as RUBI says -/
def rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluatedFunctionVariables : CalculusRule := {rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluated with
  id := "integration.rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluatedFunctionVariables"
  body := .pow (.app1 .sinh (.fn "u" (.args [(.var "x")]))) (.var "n")
  result := .var "I1"
  integrals := [("I1", .pow (.app1 .sinh (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))]) (.args [])]
  independent := ["n", "u0", "u1", "u2", "u3"]
  description := "RUBI 6.7.9 #53 for all functions u(x) that can be written as RUBI says"}

/-- The heads `rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.7.9 #54 for all functions `u(x)` that can be written as RUBI says -/
def rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluatedFunctionVariables : CalculusRule := {rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluated with
  id := "integration.rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluatedFunctionVariables"
  body := .pow (.app1 .cosh (.fn "u" (.args [(.var "x")]))) (.var "n")
  result := .var "I1"
  integrals := [("I1", .pow (.app1 .cosh (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))]) (.args [])]
  independent := ["n", "u0", "u1", "u2", "u3"]
  description := "RUBI 6.7.9 #54 for all functions u(x) that can be written as RUBI says"}

/-- The heads `rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
