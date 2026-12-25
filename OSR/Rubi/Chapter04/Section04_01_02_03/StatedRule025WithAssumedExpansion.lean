module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRule025

@[expose] public section

/-!
# Rubi section 4.1.2.3: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.2.3 #25, for every right expansion of the integrand -/
def rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluatedAssumedExpansion : CalculusRule := {rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluated with
  id := "integration.rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.1.2.3 #25, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
