module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To082
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules046To069

@[expose] public section

/-!
# Rubi section 1.2.1.3: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.1.3 #38, for every right expansion of the integrand -/
def rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated with
  id := "integration.rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.3 #38, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.3 #39, for every right expansion of the integrand -/
def rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated with
  id := "integration.rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.3 #39, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.3 #68, for every right expansion of the integrand -/
def rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingAssumedExpansion : CalculusRule := {rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting with
  id := "integration.rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.3 #68, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.3 #69, for every right expansion of the integrand -/
def rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingAssumedExpansion : CalculusRule := {rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting with
  id := "integration.rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.3 #69, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
