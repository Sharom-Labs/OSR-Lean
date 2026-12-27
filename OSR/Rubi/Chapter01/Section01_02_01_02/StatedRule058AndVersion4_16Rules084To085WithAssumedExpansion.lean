module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules044To076WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules084To128WithRootsOfQuadraticAndGeneralForms

@[expose] public section

/-!
# Rubi section 1.2.1.2: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.1.2 #58, for every right expansion of the integrand -/
def rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingAssumedExpansion : CalculusRule := {rubi01_02_01_02Rule058LinearPowerOverQuadraticRewriting with
  id := "integration.rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.2 #58, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Rule058LinearPowerOverQuadraticRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.2 #84, for every right expansion of the integrand -/
def rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingAssumedExpansion : CalculusRule := {rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.2 #84, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Version4_16Rule084LinearPowerOverQuadraticRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.2 #85, for every right expansion of the integrand -/
def rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingAssumedExpansion : CalculusRule := {rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.2 #85, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Version4_16Rule085LinearPowerOverQuadraticBinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
