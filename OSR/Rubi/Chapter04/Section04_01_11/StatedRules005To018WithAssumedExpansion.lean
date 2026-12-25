module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_01_11.StatedRules001To022

@[expose] public section

/-!
# Rubi section 4.1.11: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.1.11 #5, for every right expansion of the integrand -/
def rubi04_01_11Rule005BinomialPowerTimesSinRewritingAssumedExpansion : CalculusRule := {rubi04_01_11Rule005BinomialPowerTimesSinRewriting with
  id := "integration.rubi04_01_11Rule005BinomialPowerTimesSinRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.1.11 #5, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_01_11Rule005BinomialPowerTimesSinRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_11Rule005BinomialPowerTimesSinRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.11 #6, for every right expansion of the integrand -/
def rubi04_01_11Rule006BinomialPowerTimesCosRewritingAssumedExpansion : CalculusRule := {rubi04_01_11Rule006BinomialPowerTimesCosRewriting with
  id := "integration.rubi04_01_11Rule006BinomialPowerTimesCosRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.1.11 #6, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_01_11Rule006BinomialPowerTimesCosRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_11Rule006BinomialPowerTimesCosRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.11 #17, for every right expansion of the integrand -/
def rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewritingAssumedExpansion : CalculusRule := {rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting with
  id := "integration.rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.1.11 #17, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.1.11 #18, for every right expansion of the integrand -/
def rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewritingAssumedExpansion : CalculusRule := {rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting with
  id := "integration.rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.1.11 #18, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
