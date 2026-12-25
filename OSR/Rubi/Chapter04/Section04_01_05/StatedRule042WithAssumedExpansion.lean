module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules019To042

@[expose] public section

/-!
# Rubi section 4.1.5: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.5 #42, for every right expansion of the integrand -/
def rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluatedAssumedExpansion : CalculusRule := {rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluated with
  id := "integration.rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.1.5 #42, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
