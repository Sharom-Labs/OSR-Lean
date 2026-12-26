module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To013WithPowersOfLinearInLogOfLinear
public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
public import OSR.Rubi.Chapter03.Section03_03.StatedRules030To059AndUnreleasedRule061

@[expose] public section

/-!
# Rubi section 3.3: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.3 #11, for every right expansion of the integrand -/
def rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated with
  id := "integration.rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.3 #11, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.3 #21, for every right expansion of the integrand -/
def rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingAssumedExpansion : CalculusRule := {rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting with
  id := "integration.rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.3 #21, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule021BinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.3 #22, for every right expansion of the integrand -/
def rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingAssumedExpansion : CalculusRule := {rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting with
  id := "integration.rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .ln (.app2 .mul (.var "c") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.3 #22, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.3 #28, for every right expansion of the integrand -/
def rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingAssumedExpansion : CalculusRule := {rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting with
  id := "integration.rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.3 #28, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.3 #30, for every right expansion of the integrand -/
def rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting with
  id := "integration.rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.3 #30, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.3 #31, for every right expansion of the integrand -/
def rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluatedAssumedExpansion : CalculusRule := {rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated with
  id := "integration.rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.3 #31, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
