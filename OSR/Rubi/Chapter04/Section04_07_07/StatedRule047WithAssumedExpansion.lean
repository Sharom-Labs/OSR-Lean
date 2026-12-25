module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules038To047

@[expose] public section

/-!
# Rubi section 4.7.7: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.7.7 #47, for every right expansion of the integrand -/
def rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion : CalculusRule := {rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewriting with
  id := "integration.rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "G" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "m"))) (.pow (.fn "H" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.7.7 #47, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
