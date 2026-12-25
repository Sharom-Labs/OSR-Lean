module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_02_01_07.StatedRules001To032

@[expose] public section

/-!
# Rubi section 1.2.1.7: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.1.7 #5, for every right expansion of the integrand -/
def rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.7 #5, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule005LinearPowerTimesPolynomialTimesQuadraticPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.7 #13, for every right expansion of the integrand -/
def rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAssumedExpansion : CalculusRule := {rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.7 #13, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_07Rule013LinearPowerTimesPolynomialTimesQuadraticPowerRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
