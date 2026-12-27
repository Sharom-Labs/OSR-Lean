module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules001To012WithPowersOfLinearInArccothOrArctanh
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules045To056WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules057To067WithPowersOfLinearInArccothOrArctanh

@[expose] public section

/-!
# Rubi section 7.3.4: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 7.3.4 #11, for every right expansion of the integrand -/
def rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewritingAssumedExpansion : CalculusRule := {rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting with
  id := "integration.rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.3.4 #11, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.3.4 #12, for every right expansion of the integrand -/
def rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewritingAssumedExpansion : CalculusRule := {rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting with
  id := "integration.rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.3.4 #12, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.3.4 #51, for every right expansion of the integrand -/
def rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAssumedExpansion : CalculusRule := {rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting with
  id := "integration.rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.3.4 #51, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.3.4 #52, for every right expansion of the integrand -/
def rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewritingAssumedExpansion : CalculusRule := {rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting with
  id := "integration.rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.3.4 #52, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.3.4 #65, for every right expansion of the integrand -/
def rubi07_03_04Rule065XPowerTimesLinearInArctanhOverQuadraticBinomialRewritingAssumedExpansion : CalculusRule := {rubi07_03_04Rule065XPowerTimesLinearInArctanhOverQuadraticBinomialRewriting with
  id := "integration.rubi07_03_04Rule065XPowerTimesLinearInArctanhOverQuadraticBinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.3.4 #65, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_03_04Rule065XPowerTimesLinearInArctanhOverQuadraticBinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule065XPowerTimesLinearInArctanhOverQuadraticBinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.3.4 #66, for every right expansion of the integrand -/
def rubi07_03_04Rule066XPowerTimesLinearInArccothOverQuadraticBinomialRewritingAssumedExpansion : CalculusRule := {rubi07_03_04Rule066XPowerTimesLinearInArccothOverQuadraticBinomialRewriting with
  id := "integration.rubi07_03_04Rule066XPowerTimesLinearInArccothOverQuadraticBinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.3.4 #66, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_03_04Rule066XPowerTimesLinearInArccothOverQuadraticBinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule066XPowerTimesLinearInArccothOverQuadraticBinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.3.4 #117, for every right expansion of the integrand -/
def rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAssumedExpansion : CalculusRule := {rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting with
  id := "integration.rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.3.4 #117, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 7.3.4 #118, for every right expansion of the integrand -/
def rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewritingAssumedExpansion : CalculusRule := {rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting with
  id := "integration.rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 7.3.4 #118, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi07_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
