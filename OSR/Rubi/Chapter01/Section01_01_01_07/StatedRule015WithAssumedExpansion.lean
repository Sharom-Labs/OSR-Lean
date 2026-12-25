module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_01_01_07.StatedRules015To017

@[expose] public section

/-!
# Rubi section 1.1.1.7: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.1.7 #15, for every right expansion of the integrand -/
def rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluated with
  id := "integration.rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.1.7 #15, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
