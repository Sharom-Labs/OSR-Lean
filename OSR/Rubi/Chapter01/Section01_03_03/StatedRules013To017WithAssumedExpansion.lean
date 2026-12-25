module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules001To018
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules006To020

@[expose] public section

/-!
# Rubi section 1.3.3: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.3.3 #13, for every right expansion of the integrand -/
def rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluatedAssumedExpansion : CalculusRule := {rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluated with
  id := "integration.rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.3.3 #13, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule013PolynomialTimesPowerOfPolynomialInXSquaredOverPolynomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.3.3 #14, for every right expansion of the integrand -/
def rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluatedAssumedExpansion : CalculusRule := {rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluated with
  id := "integration.rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.3.3 #14, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule014FunctionTimesPowerOfPolynomialInXSquaredUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.3.3 #15, for every right expansion of the integrand -/
def rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluatedAssumedExpansion : CalculusRule := {rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluated with
  id := "integration.rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.3.3 #15, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule015PolynomialTimesPolynomialPowerOverPolynomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.3.3 #16, for every right expansion of the integrand -/
def rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluated with
  id := "integration.rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.3.3 #16, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule016FunctionTimesPolynomialPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.3.3 #17, for every right expansion of the integrand -/
def rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluated with
  id := "integration.rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.3.3 #17, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_03_03Rule017FunctionTimesPolynomialPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
