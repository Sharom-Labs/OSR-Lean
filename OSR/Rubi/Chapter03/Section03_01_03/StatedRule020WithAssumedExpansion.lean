module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules001To020AndUnreleasedRules018To020

@[expose] public section

/-!
# Rubi section 3.1.3: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.1.3 #20, for every right expansion of the integrand -/
def rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingAssumedExpansion : CalculusRule := {rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting with
  id := "integration.rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 3.1.3 #20, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
