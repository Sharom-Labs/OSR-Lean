module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules001To012WithPowersOfLinearInArccotOrArctan
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules034To052WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules053To068WithPowersOfXAndQuadraticBinomial

@[expose] public section

/-!
# Rubi section 5.3.4: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 5.3.4 #11, for every right expansion of the integrand -/
def rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewritingAssumedExpansion : CalculusRule := {rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting with
  id := "integration.rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := []
  description := "RUBI 5.3.4 #11, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.3.4 #12, for every right expansion of the integrand -/
def rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewritingAssumedExpansion : CalculusRule := {rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting with
  id := "integration.rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := []
  description := "RUBI 5.3.4 #12, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.3.4 #51, for every right expansion of the integrand -/
def rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAssumedExpansion : CalculusRule := {rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting with
  id := "integration.rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := []
  description := "RUBI 5.3.4 #51, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.3.4 #52, for every right expansion of the integrand -/
def rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewritingAssumedExpansion : CalculusRule := {rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting with
  id := "integration.rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := []
  description := "RUBI 5.3.4 #52, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.3.4 #65, for every right expansion of the integrand -/
def rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewritingAssumedExpansion : CalculusRule := {rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting with
  id := "integration.rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := []
  description := "RUBI 5.3.4 #65, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.3.4 #66, for every right expansion of the integrand -/
def rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewritingAssumedExpansion : CalculusRule := {rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting with
  id := "integration.rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := []
  description := "RUBI 5.3.4 #66, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.3.4 #117, for every right expansion of the integrand -/
def rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAssumedExpansion : CalculusRule := {rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting with
  id := "integration.rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.3.4 #117, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 5.3.4 #118, for every right expansion of the integrand -/
def rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewritingAssumedExpansion : CalculusRule := {rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting with
  id := "integration.rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 5.3.4 #118, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
