module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
public import OSR.Rubi.Chapter03.Section03_04.StatedRules006To027

@[expose] public section

/-!
# Rubi section 3.4: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.4 #21, for every right expansion of the integrand -/
def rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingAssumedExpansion : CalculusRule := {rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting with
  id := "integration.rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.4 #21, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule021XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.4 #26, for every right expansion of the integrand -/
def rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingAssumedExpansion : CalculusRule := {rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting with
  id := "integration.rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.4 #26, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.4 #31, for every right expansion of the integrand -/
def rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingAssumedExpansion : CalculusRule := {rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting with
  id := "integration.rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.4 #31, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule031XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
