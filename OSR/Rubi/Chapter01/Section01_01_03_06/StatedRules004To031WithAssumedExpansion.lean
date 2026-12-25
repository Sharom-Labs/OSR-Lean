module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039

@[expose] public section

/-!
# Rubi section 1.1.3.6: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.3.6 #4, for every right expansion of the integrand -/
def rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated with
  id := "integration.rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.3.6 #4, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.3.6 #18, for every right expansion of the integrand -/
def rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated with
  id := "integration.rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.3.6 #18, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.3.6 #31, for every right expansion of the integrand -/
def rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated with
  id := "integration.rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.3.6 #31, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_06Rule031XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
