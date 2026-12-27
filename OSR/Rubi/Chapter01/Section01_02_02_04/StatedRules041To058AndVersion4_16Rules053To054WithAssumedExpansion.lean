module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules037To048OfXPowerTimesQuadraticBinomialPowerOverQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules049To060OfXPowerTimesQuadraticBinomialPowerOverQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedVersion4_16Rules044To066OfXPowerWithQuadraticBinomialAndQuartic

@[expose] public section

/-!
# Rubi section 1.2.2.4: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.2.4 #41, for every right expansion of the integrand -/
def rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluated with
  id := "integration.rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.2.4 #41, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.2.4 #42, for every right expansion of the integrand -/
def rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluated with
  id := "integration.rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.2.4 #42, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.2.4 #43, for every right expansion of the integrand -/
def rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingAssumedExpansion : CalculusRule := {rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.2.4 #43, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.2.4 #44, for every right expansion of the integrand -/
def rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingAssumedExpansion : CalculusRule := {rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting with
  id := "integration.rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.2.4 #44, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.2.4 #57, for every right expansion of the integrand -/
def rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingAssumedExpansion : CalculusRule := {rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.2.4 #57, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.2.4 #58, for every right expansion of the integrand -/
def rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingAssumedExpansion : CalculusRule := {rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting with
  id := "integration.rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.2.4 #58, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.2.4 #53, for every right expansion of the integrand -/
def rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingAssumedExpansion : CalculusRule := {rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.2.4 #53, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.2.4 #54, for every right expansion of the integrand -/
def rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingAssumedExpansion : CalculusRule := {rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting with
  id := "integration.rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.2.4 #54, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_04Version4_16Rule054XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
