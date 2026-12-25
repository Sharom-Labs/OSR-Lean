module

public import OSR.HeadSemantics
public import OSR.Heads.Comparison
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Rubi.Chapter01.Section01_04_01.StatedLocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.4.1: functions of `x` in place of constants

In RUBI some variables of these rules, such as `u` and `v`, are any expressions.  Here they are
functions of `x`; the rules that these ones generalize have constants in their place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.4.1 #14 for all functions `u(x)` and `v(x)`
where the factor of the integral doesn't jump -/
def rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingDifferentiableQuotientFunctionVariables : CalculusRule := {rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting with
  id := "integration.rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingDifferentiableQuotientFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")])))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "v" (.args [(.var "x")])))) (.var "n"))
  result := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")])))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "v" (.args [(.var "x")])))) (.var "m")) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "v" (.args [(.var "x")])))) (.app2 .add (.var "m") (.var "n"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .nint (.var "n"), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")])))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "v" (.args [(.var "x")])))) (.var "m")) (.int (-1))))]) (.args [])]
  independent := ["a", "b", "m", "c", "d", "n"]
  description := "RUBI 1.4.1 #14 for all functions u(x) and v(x)"}

/-- The heads `rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingDifferentiableQuotientFunctionVariables` uses, with their registered
meanings. -/
noncomputable def rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingDifferentiableQuotientFunctionVariables.heads : List HeadSemantics :=
    [OSR.Heads.differentiable]

/-- RUBI 1.4.1 #39 for all functions `u(x)` and `v(x)`
where the factor of the integral doesn't jump -/
def rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables : CalculusRule := {rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting with
  id := "integration.rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.var "n"))
  result := .app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.var "n"))) (.pow (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.var "n")) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "m") (.var "n"))))]
  conditions := [.int (.app2 .add (.var "m") (.var "n")), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))) (.var "n"))) (.pow (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.var "n")) (.int (-1))))]) (.args [])]
  independent := ["a", "m", "b", "n"]
  description := "RUBI 1.4.1 #39 for all functions u(x) and v(x)"}

/-- The heads `rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables` uses, with their registered
meanings. -/
noncomputable def rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads : List HeadSemantics :=
    [OSR.Heads.differentiable]

end OSR.Rubi
