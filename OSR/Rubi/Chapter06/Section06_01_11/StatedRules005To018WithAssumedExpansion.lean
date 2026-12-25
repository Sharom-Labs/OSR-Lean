module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter06.Section06_01_11.StatedRules001To022

@[expose] public section

/-!
# Rubi section 6.1.11: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 6.1.11 #5, for every right expansion of the integrand -/
def rubi06_01_11Rule005BinomialPowerTimesSinhRewritingAssumedExpansion : CalculusRule := {rubi06_01_11Rule005BinomialPowerTimesSinhRewriting with
  id := "integration.rubi06_01_11Rule005BinomialPowerTimesSinhRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 6.1.11 #5, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi06_01_11Rule005BinomialPowerTimesSinhRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi06_01_11Rule005BinomialPowerTimesSinhRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.1.11 #6, for every right expansion of the integrand -/
def rubi06_01_11Rule006BinomialPowerTimesCoshRewritingAssumedExpansion : CalculusRule := {rubi06_01_11Rule006BinomialPowerTimesCoshRewriting with
  id := "integration.rubi06_01_11Rule006BinomialPowerTimesCoshRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 6.1.11 #6, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi06_01_11Rule006BinomialPowerTimesCoshRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi06_01_11Rule006BinomialPowerTimesCoshRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.1.11 #17, for every right expansion of the integrand -/
def rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewritingAssumedExpansion : CalculusRule := {rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting with
  id := "integration.rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 6.1.11 #17, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 6.1.11 #18, for every right expansion of the integrand -/
def rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewritingAssumedExpansion : CalculusRule := {rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting with
  id := "integration.rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 6.1.11 #18, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
