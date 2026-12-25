module

public import OSR.HeadSemantics
public import OSR.Heads.Comparison
public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To111AndUnreleasedRule090AndVersion4_16Rules001To061

@[expose] public section

/-!
# Rubi section 2.3: functions of `x` in place of constants

In RUBI some variables of these rules, such as `u` and `v`, are any expressions.  Here they are
functions of `x`; the rules that these ones generalize have constants in their place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 2.3 #97 for all functions `u(x)` and `v(x)`
where the factor of the integral doesn't jump -/
def rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables : CalculusRule := {rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewriting with
  id := "integration.rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.fn "v" (.args [(.var "x")])))) (.var "n"))
  result := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.fn "v" (.args [(.var "x")])))) (.var "n")) (.pow (.pow (.var "F") (.app2 .mul (.var "n") (.fn "v" (.args [(.var "x")])))) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "n") (.fn "v" (.args [(.var "x")])))))]
  conditions := [.defined (.pow (.var "F") (.var "n")), .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.fn "v" (.args [(.var "x")])))) (.var "n")) (.pow (.pow (.var "F") (.app2 .mul (.var "n") (.fn "v" (.args [(.var "x")])))) (.int (-1))))]) (.args [])]
  independent := ["a", "F", "n"]
  description := "RUBI 2.3 #97 for all functions u(x) and v(x)"}

/-- The heads `rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables` uses, with their registered
meanings. -/
noncomputable def rubi02_03Rule097FunctionTimesPowerOfExpOfFunctionRewritingDifferentiableQuotientFunctionVariables.heads : List HeadSemantics :=
    [OSR.Heads.differentiable]

end OSR.Rubi
