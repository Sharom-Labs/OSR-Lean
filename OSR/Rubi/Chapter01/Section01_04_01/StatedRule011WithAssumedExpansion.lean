module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRule011

@[expose] public section

/-!
# Rubi section 1.4.1: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.4.1 #11, for every right expansion of the integrand -/
def rubi01_04_01Rule011XPowerTimesFunctionUnevaluatedAssumedExpansion : CalculusRule := {rubi01_04_01Rule011XPowerTimesFunctionUnevaluated with
  id := "integration.rubi01_04_01Rule011XPowerTimesFunctionUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "u" (.args [(.var "x")]))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.4.1 #11, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_04_01Rule011XPowerTimesFunctionUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_04_01Rule011XPowerTimesFunctionUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
