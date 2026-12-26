module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules066To090WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear

@[expose] public section

/-!
# Rubi section 1.1.2.9: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.2.9 #19, for every right expansion of the integrand -/
def rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluated with
  id := "integration.rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.2.9 #19, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.2.9 #24, for every right expansion of the integrand -/
def rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewritingAssumedExpansion : CalculusRule := {rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewriting with
  id := "integration.rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.2.9 #24, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.2.9 #76, for every right expansion of the integrand -/
def rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.2.9 #76, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.2.9 #78, for every right expansion of the integrand -/
def rubi01_01_02_09Rule078TwoLinearPowersTimesQuadraticBinomialPowerRewritingAssumedExpansion : CalculusRule := {rubi01_01_02_09Rule078TwoLinearPowersTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_01_02_09Rule078TwoLinearPowersTimesQuadraticBinomialPowerRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.2.9 #78, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_02_09Rule078TwoLinearPowersTimesQuadraticBinomialPowerRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_09Rule078TwoLinearPowersTimesQuadraticBinomialPowerRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.1.2.9 #112, for every right expansion of the integrand -/
def rubi01_01_02_09Rule112TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion : CalculusRule := {rubi01_01_02_09Rule112TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated with
  id := "integration.rubi01_01_02_09Rule112TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 1.1.2.9 #112, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi01_01_02_09Rule112TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_09Rule112TwoLinearPowersTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
