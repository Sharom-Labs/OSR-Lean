module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042

@[expose] public section

/-!
# Rubi section 3.5: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.5 #11, for every right expansion of the integrand -/
def rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewritingAssumedExpansion : CalculusRule := {rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting with
  id := "integration.rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P1" (.args [(.var "x")])) (.pow (.fn "Q1" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.5 #11, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 3.5 #12, for every right expansion of the integrand -/
def rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluatedAssumedExpansion : CalculusRule := {rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated with
  id := "integration.rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P1" (.args [(.var "x")])) (.pow (.fn "Q1" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.5 #12, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
