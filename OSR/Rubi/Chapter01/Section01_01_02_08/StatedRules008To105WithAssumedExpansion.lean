module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To022WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial

@[expose] public section

/-!
# Rubi section 1.1.2.8: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.2.8 #8, for every right expansion of the integrand -/
def rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated with
  id := "integration.rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.2.8 #8, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.2.8 #70, for every right expansion of the integrand -/
def rubi01_01_02_08Rule070XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_02_08Rule070XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_01_02_08Rule070XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.2.8 #70, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_02_08Rule070XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule070XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.2.8 #103, for every right expansion of the integrand -/
def rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.2.8 #103, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.2.8 #105, for every right expansion of the integrand -/
def rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAssumedExpansion : CalculusRule := {rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.2.8 #105, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
