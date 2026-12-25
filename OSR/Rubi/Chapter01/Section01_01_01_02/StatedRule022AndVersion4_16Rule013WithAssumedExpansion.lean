module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023

@[expose] public section

/-!
# Rubi section 1.1.1.2: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.1.2 #22, for every right expansion of the integrand -/
def rubi01_01_01_02Rule022TwoLinearPowersUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_01_02Rule022TwoLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_02Rule022TwoLinearPowersUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.1.2 #22, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_01_02Rule022TwoLinearPowersUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_02Rule022TwoLinearPowersUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.1.2 #13, for every right expansion of the integrand -/
def rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.1.2 #13, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_02Version4_16Rule013TwoLinearPowersUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
