module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To111AndUnreleasedRule090AndVersion4_16Rules001To061
public import OSR.Rubi.Chapter02.Section02_03.StatedRules002To107AndUnreleasedRule094AndVersion4_16Rules002To003
public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To106AndUnreleasedRule107AndVersion4_16Rules004To030

@[expose] public section

/-!
# Rubi section 2.3: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 2.3 #63, for every right expansion of the integrand -/
def rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewritingAssumedExpansion : CalculusRule := {rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewriting with
  id := "integration.rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "q"))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 2.3 #63, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule063LinearPowerTimesTwoPowersOfLinearInExpRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 2.3 #77, for every right expansion of the integrand -/
def rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewritingAssumedExpansion : CalculusRule := {rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting with
  id := "integration.rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 2.3 #77, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 2.3 #78, for every right expansion of the integrand -/
def rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewritingAssumedExpansion : CalculusRule := {rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewriting with
  id := "integration.rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 2.3 #78, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule078ExpOfLinearPowerOverQuadraticBinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 2.3 #79, for every right expansion of the integrand -/
def rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewritingAssumedExpansion : CalculusRule := {rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting with
  id := "integration.rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 2.3 #79, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 2.3 #80, for every right expansion of the integrand -/
def rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewritingAssumedExpansion : CalculusRule := {rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting with
  id := "integration.rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 2.3 #80, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 2.3 #33, for every right expansion of the integrand -/
def rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewritingAssumedExpansion : CalculusRule := {rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting with
  id := "integration.rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewritingAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 2.3 #33, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewritingAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewritingAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
