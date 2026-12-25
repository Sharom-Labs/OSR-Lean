module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030

@[expose] public section

/-!
# Rubi section 7.1.4: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.1.4 #28, for every right expansion of the integrand -/
def rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion : CalculusRule := {rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting with
  id := "integration.rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.1.4 #28, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
