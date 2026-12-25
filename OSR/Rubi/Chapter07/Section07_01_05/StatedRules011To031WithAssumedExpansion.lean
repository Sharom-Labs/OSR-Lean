module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules005To027AndUnreleasedRules021To027
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules028To031

@[expose] public section

/-!
# Rubi section 7.1.5: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.1.5 #11, for every right expansion of the integrand -/
def rubi07_01_05Rule011PolynomialTimesLinearPowerTimesPowerOfLinearInArcsinhUnevaluatedAssumedExpansion : CalculusRule := {rubi07_01_05Rule011PolynomialTimesLinearPowerTimesPowerOfLinearInArcsinhUnevaluated with
  id := "integration.rubi07_01_05Rule011PolynomialTimesLinearPowerTimesPowerOfLinearInArcsinhUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.1.5 #11, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_01_05Rule011PolynomialTimesLinearPowerTimesPowerOfLinearInArcsinhUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_01_05Rule011PolynomialTimesLinearPowerTimesPowerOfLinearInArcsinhUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.1.5 #24, for every right expansion of the integrand -/
def rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingAssumedExpansion : CalculusRule := {rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting with
  id := "integration.rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.1.5 #24, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.1.5 #27, for every right expansion of the integrand -/
def rubi07_01_05Rule027PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArcsinhUnevaluatedAssumedExpansion : CalculusRule := {rubi07_01_05Rule027PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArcsinhUnevaluated with
  id := "integration.rubi07_01_05Rule027PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArcsinhUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.1.5 #27, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_01_05Rule027PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArcsinhUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_01_05Rule027PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArcsinhUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.1.5 #28, for every right expansion of the integrand -/
def rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewriting with
  id := "integration.rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.1.5 #28, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_01_05Rule028PolynomialTimesArcsinhPowerOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.1.5 #29, for every right expansion of the integrand -/
def rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluatedAssumedExpansion : CalculusRule := {rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluated with
  id := "integration.rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.1.5 #29, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_01_05Rule029PolynomialTimesPowerOfLinearInArcsinhOverPolynomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.1.5 #30, for every right expansion of the integrand -/
def rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewriting with
  id := "integration.rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.1.5 #30, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_01_05Rule030PolynomialTimesQuadraticBinomialPowerTimesArcsinhPowerOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.1.5 #31, for every right expansion of the integrand -/
def rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewriting with
  id := "integration.rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.1.5 #31, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_01_05Rule031TwoPolynomialPowersTimesPowerOfLinearInArcsinhOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
