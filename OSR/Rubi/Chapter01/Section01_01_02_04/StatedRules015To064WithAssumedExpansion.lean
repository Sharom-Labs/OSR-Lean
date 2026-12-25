module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065

@[expose] public section

/-!
# Rubi section 1.1.2.4: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.2.4 #64, for every right expansion of the integrand -/
def rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluated with
  id := "integration.rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.2.4 #64, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.2.4 #15, for every right expansion of the integrand -/
def rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated with
  id := "integration.rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.2.4 #15, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.2.4 #18, for every right expansion of the integrand -/
def rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated with
  id := "integration.rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.2.4 #18, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
