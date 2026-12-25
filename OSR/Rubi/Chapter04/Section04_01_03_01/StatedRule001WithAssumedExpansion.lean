module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRule001

@[expose] public section

/-!
# Rubi section 4.1.3.1: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.3.1 #1, for every right expansion of the integrand -/
def rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluatedAssumedExpansion : CalculusRule := {rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluated with
  id := "integration.rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.1.3.1 #1, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
