module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_03_01Version4_16.StatedVersion4_16Rule003

@[expose] public section

/-!
# Rubi section 1.3.1: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.3.1 #3, for every right expansion of the integrand -/
def rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated with
  id := "integration.rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.pow (.fn "P" (.args [(.var "x")])) (.var "p")), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.3.1 #3, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
