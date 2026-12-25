module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules011To097

@[expose] public section

/-!
# Rubi section 4.1.2.2: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.2.2 #67, for every right expansion of the integrand -/
def rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewritingAssumedExpansion : CalculusRule := {rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewriting with
  id := "integration.rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.1.2.2 #67, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_02_02Rule067CosPowerTimesSinPowerOverLinearInSinRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.2.2 #82, for every right expansion of the integrand -/
def rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAssumedExpansion : CalculusRule := {rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting with
  id := "integration.rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.1.2.2 #82, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_02_02Rule082CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.2.2 #94, for every right expansion of the integrand -/
def rubi04_01_02_02Rule094CosPowerTimesTwoPowersOfLinearInSinUnevaluatedAssumedExpansion : CalculusRule := {rubi04_01_02_02Rule094CosPowerTimesTwoPowersOfLinearInSinUnevaluated with
  id := "integration.rubi04_01_02_02Rule094CosPowerTimesTwoPowersOfLinearInSinUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.1.2.2 #94, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_01_02_02Rule094CosPowerTimesTwoPowersOfLinearInSinUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_02_02Rule094CosPowerTimesTwoPowersOfLinearInSinUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
