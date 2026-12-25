module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRules012To022

@[expose] public section

/-!
# Rubi section 3.2.3: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.2.3 #19, for every right expansion of the integrand -/
def rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting with
  id := "integration.rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.2.3 #19, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
