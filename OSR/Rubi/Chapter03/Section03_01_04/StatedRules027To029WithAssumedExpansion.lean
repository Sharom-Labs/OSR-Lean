module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules002To029AndUnreleasedRules024To027

@[expose] public section

/-!
# Rubi section 3.1.4: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.1.4 #27, for every right expansion of the integrand -/
def rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewritingAssumedExpansion : CalculusRule := {rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting with
  id := "integration.rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.1.4 #27, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.1.4 #29, for every right expansion of the integrand -/
def rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingAssumedExpansion : CalculusRule := {rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting with
  id := "integration.rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.1.4 #29, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
