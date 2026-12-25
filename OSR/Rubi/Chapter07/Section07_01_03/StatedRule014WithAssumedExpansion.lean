module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter07.Section07_01_03.StatedRules002To017

@[expose] public section

/-!
# Rubi section 7.1.3: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.1.3 #14, for every right expansion of the integrand -/
def rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion : CalculusRule := {rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting with
  id := "integration.rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.1.3 #14, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
