module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules002To048

@[expose] public section

/-!
# Rubi section 1.1.3.7: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.3.7 #40, for every right expansion of the integrand -/
def rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated with
  id := "integration.rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.3.7 #40, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
