module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules001To058

@[expose] public section

/-!
# Rubi section 1.2.1.5: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.1.5 #25, for every right expansion of the integrand -/
def rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated with
  id := "integration.rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.5 #25, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_05Rule025QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
