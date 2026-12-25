module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules029To055AndUnreleasedRules041To042AndVersion4_16Rules002To004
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules001To048AndUnreleasedRules025To040AndVersion4_16Rules007To018

@[expose] public section

/-!
# Rubi section 1.2.2.7: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.2.7 #39, for every right expansion of the integrand -/
def rubi01_02_02_07Rule039PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_02_07Rule039PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated with
  id := "integration.rubi01_02_02_07Rule039PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.2.7 #39, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_02_07Rule039PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule039PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.2.7 #40, for every right expansion of the integrand -/
def rubi01_02_02_07Rule040PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_02_07Rule040PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated with
  id := "integration.rubi01_02_02_07Rule040PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.2.7 #40, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_02_07Rule040PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule040PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.2.7 #50, for every right expansion of the integrand -/
def rubi01_02_02_07Rule050PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_02_07Rule050PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_07Rule050PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.2.7 #50, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_02_07Rule050PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule050PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.2.7 #51, for every right expansion of the integrand -/
def rubi01_02_02_07Rule051PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_02_07Rule051PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_07Rule051PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.2.7 #51, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_02_07Rule051PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule051PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.2.7 #7, for every right expansion of the integrand -/
def rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluated with
  id := "integration.rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.2.7 #7, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Version4_16Rule007PolynomialInXSquaredTimesTwoPolynomialPowersUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.2.7 #8, for every right expansion of the integrand -/
def rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated with
  id := "integration.rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.2.2.7 #8, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Version4_16Rule008PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
