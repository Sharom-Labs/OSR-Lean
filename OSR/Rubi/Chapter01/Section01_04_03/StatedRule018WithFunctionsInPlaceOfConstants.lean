module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063

@[expose] public section

/-!
# Rubi section 1.4.3: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.4.3 #18 for all functions `u(x)` and `v(x)` that can be written as RUBI says -/
def rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables : CalculusRule := {rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluated with
  id := "integration.rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables"
  body := .pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.pow (.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .mul (.var "f") (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2)))) (.var "n")))) (.var "p")
  result := .var "I1"
  integrals := [("I1", .pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "n")))) (.var "p"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))]) (.args []),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["g", "h", "f", "n", "p", "u0", "u1", "v0", "v1", "v2"]
  description := "RUBI 1.4.3 #18 for all functions u(x) and v(x) that can be written as RUBI says"}

/-- The heads `rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
