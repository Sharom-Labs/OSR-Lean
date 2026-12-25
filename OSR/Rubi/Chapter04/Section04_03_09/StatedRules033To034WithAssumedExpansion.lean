module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_03_09.StatedRules005To034

@[expose] public section

/-!
# Rubi section 4.3.9: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.3.9 #33, for every right expansion of the integrand -/
def rubi04_03_09Rule033LinearInTanTimesPowerOfQuadraticInTanUnevaluatedAssumedExpansion : CalculusRule := {rubi04_03_09Rule033LinearInTanTimesPowerOfQuadraticInTanUnevaluated with
  id := "integration.rubi04_03_09Rule033LinearInTanTimesPowerOfQuadraticInTanUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.3.9 #33, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_03_09Rule033LinearInTanTimesPowerOfQuadraticInTanUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_03_09Rule033LinearInTanTimesPowerOfQuadraticInTanUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.3.9 #34, for every right expansion of the integrand -/
def rubi04_03_09Rule034LinearInCotTimesPowerOfQuadraticInCotUnevaluatedAssumedExpansion : CalculusRule := {rubi04_03_09Rule034LinearInCotTimesPowerOfQuadraticInCotUnevaluated with
  id := "integration.rubi04_03_09Rule034LinearInCotTimesPowerOfQuadraticInCotUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.3.9 #34, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_03_09Rule034LinearInCotTimesPowerOfQuadraticInCotUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_03_09Rule034LinearInCotTimesPowerOfQuadraticInCotUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
