module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules005To029AndUnreleasedRules023To029
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules030To033

@[expose] public section

/-!
# Rubi section 7.2.5: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.2.5 #11, for every right expansion of the integrand -/
def rubi07_02_05Rule011PolynomialTimesLinearPowerTimesPowerOfLinearInArccoshUnevaluatedAssumedExpansion : CalculusRule := {rubi07_02_05Rule011PolynomialTimesLinearPowerTimesPowerOfLinearInArccoshUnevaluated with
  id := "integration.rubi07_02_05Rule011PolynomialTimesLinearPowerTimesPowerOfLinearInArccoshUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.2.5 #11, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_02_05Rule011PolynomialTimesLinearPowerTimesPowerOfLinearInArccoshUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule011PolynomialTimesLinearPowerTimesPowerOfLinearInArccoshUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.2.5 #26, for every right expansion of the integrand -/
def rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewritingAssumedExpansion : CalculusRule := {rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting with
  id := "integration.rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.2.5 #26, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.2.5 #29, for every right expansion of the integrand -/
def rubi07_02_05Rule029PolynomialTimesPowerOfLinearInLinearTimesPowerOfLinearInArccoshUnevaluatedAssumedExpansion : CalculusRule := {rubi07_02_05Rule029PolynomialTimesPowerOfLinearInLinearTimesPowerOfLinearInArccoshUnevaluated with
  id := "integration.rubi07_02_05Rule029PolynomialTimesPowerOfLinearInLinearTimesPowerOfLinearInArccoshUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "f") (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p")))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.2.5 #29, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_02_05Rule029PolynomialTimesPowerOfLinearInLinearTimesPowerOfLinearInArccoshUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule029PolynomialTimesPowerOfLinearInLinearTimesPowerOfLinearInArccoshUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.2.5 #30, for every right expansion of the integrand -/
def rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting with
  id := "integration.rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.2.5 #30, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.2.5 #31, for every right expansion of the integrand -/
def rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluatedAssumedExpansion : CalculusRule := {rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated with
  id := "integration.rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.2.5 #31, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.2.5 #32, for every right expansion of the integrand -/
def rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting with
  id := "integration.rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.pow (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.2.5 #32, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.2.5 #33, for every right expansion of the integrand -/
def rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting with
  id := "integration.rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.2.5 #33, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
