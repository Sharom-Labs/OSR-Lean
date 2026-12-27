module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules021To040OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules041To066OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules094To109OfTwoPowersOfLinearAndQuadraticPower

@[expose] public section

/-!
# Rubi section 1.2.1.4: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.1.4 #38, for every right expansion of the integrand -/
def rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.4 #38, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.4 #40, for every right expansion of the integrand -/
def rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.4 #40, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.4 #41, for every right expansion of the integrand -/
def rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewritingAssumedExpansion : CalculusRule := {rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.4 #41, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.4 #42, for every right expansion of the integrand -/
def rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewritingAssumedExpansion : CalculusRule := {rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.4 #42, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.4 #47, for every right expansion of the integrand -/
def rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.4 #47, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.4 #48, for every right expansion of the integrand -/
def rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.4 #48, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.4 #63, for every right expansion of the integrand -/
def rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewritingAssumedExpansion : CalculusRule := {rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting with
  id := "integration.rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.4 #63, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.4 #64, for every right expansion of the integrand -/
def rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewritingAssumedExpansion : CalculusRule := {rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting with
  id := "integration.rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.4 #64, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.4 #105, for every right expansion of the integrand -/
def rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.4 #105, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.4 #106, for every right expansion of the integrand -/
def rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.4 #106, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
