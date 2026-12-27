module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules025To042WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules093To118WithPowersOfLinear

@[expose] public section

/-!
# Rubi section 1.2.1.3: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.1.3 #20, for every right expansion of the integrand -/
def rubi01_02_01_03Rule020TwoLinearPowersOverQuadraticUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_01_03Rule020TwoLinearPowersOverQuadraticUnevaluated with
  id := "integration.rubi01_02_01_03Rule020TwoLinearPowersOverQuadraticUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.3 #20, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_03Rule020TwoLinearPowersOverQuadraticUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Rule020TwoLinearPowersOverQuadraticUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.3 #25, for every right expansion of the integrand -/
def rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewritingAssumedExpansion : CalculusRule := {rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting with
  id := "integration.rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.3 #25, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.3 #81, for every right expansion of the integrand -/
def rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.3 #81, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.3 #83, for every right expansion of the integrand -/
def rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewritingAssumedExpansion : CalculusRule := {rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.3 #83, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.1.3 #114, for every right expansion of the integrand -/
def rubi01_02_01_03Rule114TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_01_03Rule114TwoLinearPowersTimesQuadraticPowerUnevaluated with
  id := "integration.rubi01_02_01_03Rule114TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.1.3 #114, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_01_03Rule114TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Rule114TwoLinearPowersTimesQuadraticPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
