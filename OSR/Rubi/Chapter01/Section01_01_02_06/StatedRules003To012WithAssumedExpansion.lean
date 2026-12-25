module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_01_02_06.StatedRules001To020

@[expose] public section

/-!
# Rubi section 1.1.2.6: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.2.6 #3, for every right expansion of the integrand -/
def rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated with
  id := "integration.rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.2.6 #3, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.2.6 #12, for every right expansion of the integrand -/
def rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluated with
  id := "integration.rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.2.6 #12, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_06Rule012XPowerTimesTwoQuadraticBinomialPowersOverQuadraticBinomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
