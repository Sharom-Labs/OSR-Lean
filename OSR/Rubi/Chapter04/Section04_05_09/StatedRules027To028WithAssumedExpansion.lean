module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_05_09.StatedRules005To028

@[expose] public section

/-!
# Rubi section 4.5.9: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.5.9 #27, for every right expansion of the integrand -/
def rubi04_05_09Rule027LinearInSecTimesPowerOfQuadraticInSecUnevaluatedAssumedExpansion : CalculusRule := {rubi04_05_09Rule027LinearInSecTimesPowerOfQuadraticInSecUnevaluated with
  id := "integration.rubi04_05_09Rule027LinearInSecTimesPowerOfQuadraticInSecUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.5.9 #27, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_05_09Rule027LinearInSecTimesPowerOfQuadraticInSecUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_05_09Rule027LinearInSecTimesPowerOfQuadraticInSecUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.5.9 #28, for every right expansion of the integrand -/
def rubi04_05_09Rule028LinearInCscTimesPowerOfQuadraticInCscUnevaluatedAssumedExpansion : CalculusRule := {rubi04_05_09Rule028LinearInCscTimesPowerOfQuadraticInCscUnevaluated with
  id := "integration.rubi04_05_09Rule028LinearInCscTimesPowerOfQuadraticInCscUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.5.9 #28, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_05_09Rule028LinearInCscTimesPowerOfQuadraticInCscUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_05_09Rule028LinearInCscTimesPowerOfQuadraticInCscUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
