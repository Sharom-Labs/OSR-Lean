module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter09.Section09_03.StatedRules009To068
public import OSR.Rubi.Chapter09.Section09_03.StatedRules048To064
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067

@[expose] public section

/-!
# Rubi section 9.3: rules that assume a right expansion of the integrand

RUBI's results for these rules are the integral of the expanded integrand, and what the expansion is
depends on the case.  Here the integral has a function `expansion(x)`, with the condition
`osr1#rewrites` that it has the values of the integrand.  RUBI's own expansion isn't checked by this.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 9.3 #62, for every right expansion of the integrand -/
def rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluatedAssumedExpansion : CalculusRule := {rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated with
  id := "integration.rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.fn "f" (.args [(.fn "u" (.args [(.var "x")]))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "u" (.args [(.var "x")])) (.var "n")))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 9.3 #62, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 9.3 #9, for every right expansion of the integrand -/
def rubi09_03Rule009FunctionUnevaluatedAssumedExpansion : CalculusRule := {rubi09_03Rule009FunctionUnevaluated with
  id := "integration.rubi09_03Rule009FunctionUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.var "u"), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 9.3 #9, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi09_03Rule009FunctionUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule009FunctionUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 9.3 #47, for every right expansion of the integrand -/
def rubi09_03Rule047FunctionOverBinomialUnevaluatedAssumedExpansion : CalculusRule := {rubi09_03Rule047FunctionOverBinomialUnevaluated with
  id := "integration.rubi09_03Rule047FunctionOverBinomialUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 9.3 #47, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi09_03Rule047FunctionOverBinomialUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule047FunctionOverBinomialUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 9.3 #64, for every right expansion of the integrand -/
def rubi09_03Rule064FunctionUnevaluatedAssumedExpansion : CalculusRule := {rubi09_03Rule064FunctionUnevaluated with
  id := "integration.rubi09_03Rule064FunctionUnevaluatedAssumedExpansion"
  integrals := [("I1", .fn "expansion" (.args [(.var "x")]))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.fn "expansion" (.args [(.var "x")]))]) (.args [])]
  description := "RUBI 9.3 #64, for every function expansion(x) that equals the integrand where it has a value"}

/-- The heads `rubi09_03Rule064FunctionUnevaluatedAssumedExpansion` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule064FunctionUnevaluatedAssumedExpansion.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
