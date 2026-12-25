module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules009To054AndUnreleasedRules041To054
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules055To062

@[expose] public section

/-!
# Rubi section 5.1.5: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 5.1.5 #21, for every right expansion of the integrand -/
def rubi05_01_05Rule021PolynomialTimesLinearPowerTimesPowerOfLinearInArcsinUnevaluatedAssumedExpansion : CalculusRule := {rubi05_01_05Rule021PolynomialTimesLinearPowerTimesPowerOfLinearInArcsinUnevaluated with
  id := "integration.rubi05_01_05Rule021PolynomialTimesLinearPowerTimesPowerOfLinearInArcsinUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.5 #21, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_05Rule021PolynomialTimesLinearPowerTimesPowerOfLinearInArcsinUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule021PolynomialTimesLinearPowerTimesPowerOfLinearInArcsinUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.1.5 #22, for every right expansion of the integrand -/
def rubi05_01_05Rule022PolynomialTimesLinearPowerTimesPowerOfLinearInArccosUnevaluatedAssumedExpansion : CalculusRule := {rubi05_01_05Rule022PolynomialTimesLinearPowerTimesPowerOfLinearInArccosUnevaluated with
  id := "integration.rubi05_01_05Rule022PolynomialTimesLinearPowerTimesPowerOfLinearInArccosUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.5 #22, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_05Rule022PolynomialTimesLinearPowerTimesPowerOfLinearInArccosUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule022PolynomialTimesLinearPowerTimesPowerOfLinearInArccosUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.1.5 #47, for every right expansion of the integrand -/
def rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedAssumedExpansion : CalculusRule := {rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated with
  id := "integration.rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.5 #47, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.1.5 #48, for every right expansion of the integrand -/
def rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedAssumedExpansion : CalculusRule := {rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated with
  id := "integration.rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.5 #48, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.1.5 #53, for every right expansion of the integrand -/
def rubi05_01_05Rule053PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArcsinUnevaluatedAssumedExpansion : CalculusRule := {rubi05_01_05Rule053PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArcsinUnevaluated with
  id := "integration.rubi05_01_05Rule053PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArcsinUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.5 #53, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_05Rule053PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArcsinUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule053PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArcsinUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.1.5 #54, for every right expansion of the integrand -/
def rubi05_01_05Rule054PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArccosUnevaluatedAssumedExpansion : CalculusRule := {rubi05_01_05Rule054PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArccosUnevaluated with
  id := "integration.rubi05_01_05Rule054PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArccosUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.5 #54, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_05Rule054PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArccosUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule054PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArccosUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.1.5 #55, for every right expansion of the integrand -/
def rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting with
  id := "integration.rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.5 #55, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.1.5 #56, for every right expansion of the integrand -/
def rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting with
  id := "integration.rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.5 #56, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.1.5 #57, for every right expansion of the integrand -/
def rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluatedAssumedExpansion : CalculusRule := {rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated with
  id := "integration.rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.5 #57, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.1.5 #58, for every right expansion of the integrand -/
def rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluatedAssumedExpansion : CalculusRule := {rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated with
  id := "integration.rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.5 #58, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.1.5 #59, for every right expansion of the integrand -/
def rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting with
  id := "integration.rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.5 #59, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.1.5 #60, for every right expansion of the integrand -/
def rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting with
  id := "integration.rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.5 #60, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.1.5 #61, for every right expansion of the integrand -/
def rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting with
  id := "integration.rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.5 #61, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.1.5 #62, for every right expansion of the integrand -/
def rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewritingAssumedExpansion : CalculusRule := {rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting with
  id := "integration.rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.1.5 #62, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
