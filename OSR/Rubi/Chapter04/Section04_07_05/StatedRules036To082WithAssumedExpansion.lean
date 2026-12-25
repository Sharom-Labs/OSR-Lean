module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules001To085
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules012To083AndUnreleasedRule072

@[expose] public section

/-!
# Rubi section 4.7.5: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.7.5 #82, for every right expansion of the integrand -/
def rubi04_07_05Rule082FunctionUnevaluatedAssumedExpansion : CalculusRule := {rubi04_07_05Rule082FunctionUnevaluated with
  id := "integration.rubi04_07_05Rule082FunctionUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.7.5 #82, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_07_05Rule082FunctionUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule082FunctionUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.7.5 #36, for every right expansion of the integrand -/
def rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedAssumedExpansion : CalculusRule := {rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluated with
  id := "integration.rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.fn "F" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "p")) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "q"))) (.pow (.fn "H" (.args [(.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))])) (.var "r"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 4.7.5 #36, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
