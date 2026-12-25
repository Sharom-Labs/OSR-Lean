module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules001To051
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules029To060AndUnreleasedRules058To059

@[expose] public section

/-!
# Rubi section 3.1.5: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.1.5 #32, for every right expansion of the integrand -/
def rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated with
  id := "integration.rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "q"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.1.5 #32, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.1.5 #29, for every right expansion of the integrand -/
def rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting with
  id := "integration.rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.1.5 #29, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.1.5 #30, for every right expansion of the integrand -/
def rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluatedAssumedExpansion : CalculusRule := {rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated with
  id := "integration.rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.1.5 #30, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
