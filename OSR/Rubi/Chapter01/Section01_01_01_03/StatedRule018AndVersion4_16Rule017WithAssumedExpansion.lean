module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear

@[expose] public section

/-!
# Rubi section 1.1.1.3: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.1.3 #18, for every right expansion of the integrand -/
def rubi01_01_01_03Rule018ThreeLinearPowersUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_01_03Rule018ThreeLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_03Rule018ThreeLinearPowersUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.1.3 #18, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_01_03Rule018ThreeLinearPowersUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule018ThreeLinearPowersUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.1.3 #17, for every right expansion of the integrand -/
def rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.1.3 #17, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
