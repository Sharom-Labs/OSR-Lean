module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules039To060OfXPowerOverSqrtQuadraticBinomialAndGeneralForms

@[expose] public section

/-!
# Rubi section 5.1.4: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 5.1.4 #55, for every right expansion of the integrand -/
def rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAssumedExpansion : CalculusRule := {rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting with
  id := "integration.rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.4 #55, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.1.4 #56, for every right expansion of the integrand -/
def rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAssumedExpansion : CalculusRule := {rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting with
  id := "integration.rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.4 #56, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
