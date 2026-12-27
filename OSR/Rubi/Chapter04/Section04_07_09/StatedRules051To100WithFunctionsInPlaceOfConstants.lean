module

public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules023To069
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules032To079WithSinOrCosOfFunctionOrReciprocal
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX

@[expose] public section

/-!
# Rubi section 4.7.9: functions of `x` in place of constants

In RUBI some variables of these rules, such as `u` and `v`, are any expressions.  Here they are
functions of `x`; the rules that these ones generalize have constants in their place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 4.7.9 #53 for all functions `u(x)` and `v(x)` -/
def rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables : CalculusRule := {rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting with
  id := "integration.rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.app2 .add (.var "p") (.var "q"))))]
  conditions := []
  independent := ["p", "q"]
  description := "RUBI 4.7.9 #53 for all functions u(x) and v(x)"}

/-- The heads `rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #54 for all functions `u(x)` and `v(x)` -/
def rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables : CalculusRule := {rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting with
  id := "integration.rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "q"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.app2 .add (.var "p") (.var "q"))))]
  conditions := []
  independent := ["p", "q"]
  description := "RUBI 4.7.9 #54 for all functions u(x) and v(x)"}

/-- The heads `rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #59 for all functions `u(x)` and `v(x)` -/
def rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables : CalculusRule := {rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting with
  id := "integration.rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "p"))
  result := .app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.int 2) (.var "p")) (.int (-1)))) (.var "I1")
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sin (.app2 .mul (.int 2) (.fn "v" (.args [(.var "x")])))) (.var "p")))]
  conditions := [.int (.var "p")]
  independent := ["p"]
  description := "RUBI 4.7.9 #59 for all functions u(x) and v(x)"}

/-- The heads `rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #92 for all functions `v(x)` -/
def rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingFunctionVariables : CalculusRule := {rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting with
  id := "integration.rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.pow (.app1 .sec (.fn "v" (.args [(.var "x")]))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.fn "v" (.args [(.var "x")]))))) (.var "n"))
  integrals := [("I1", .pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.fn "v" (.args [(.var "x")])))) (.app2 .mul (.var "b") (.app1 .sin (.fn "v" (.args [(.var "x")]))))) (.var "n"))]
  independent := ["m", "a", "b", "n"]
  description := "RUBI 4.7.9 #92 for all functions v(x)"}

/-- The heads `rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #93 for all functions `v(x)` -/
def rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingFunctionVariables : CalculusRule := {rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting with
  id := "integration.rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.pow (.app1 .csc (.fn "v" (.args [(.var "x")]))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.fn "v" (.args [(.var "x")]))))) (.var "n"))
  integrals := [("I1", .pow (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.fn "v" (.args [(.var "x")])))) (.app2 .mul (.var "a") (.app1 .sin (.fn "v" (.args [(.var "x")]))))) (.var "n"))]
  independent := ["m", "a", "b", "n"]
  description := "RUBI 4.7.9 #93 for all functions v(x)"}

/-- The heads `rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #100 for all functions `u(x)` and `v(x)` -/
def rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariables : CalculusRule := {rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting with
  id := "integration.rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.fn "v" (.args [(.var "x")])))) (.app2 .mul (.var "b") (.app1 .sin (.fn "v" (.args [(.var "x")]))))) (.var "n"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.fn "v" (.args [(.var "x")]))))) (.var "n")))]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0), .ne (.var "b") (.int 0)]
  independent := ["a", "b", "n"]
  description := "RUBI 4.7.9 #100 for all functions u(x) and v(x)"}

/-- The heads `rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 4.7.9 #51 for all functions `u(x)` that can be written as RUBI says -/
def rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluatedFunctionVariables : CalculusRule := {rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluated with
  id := "integration.rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluatedFunctionVariables"
  body := .pow (.app1 .sin (.fn "u" (.args [(.var "x")]))) (.var "n")
  result := .var "I1"
  integrals := [("I1", .pow (.app1 .sin (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))]) (.args [])]
  independent := ["n", "u0", "u1", "u2", "u3"]
  description := "RUBI 4.7.9 #51 for all functions u(x) that can be written as RUBI says"}

/-- The heads `rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 4.7.9 #52 for all functions `u(x)` that can be written as RUBI says -/
def rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluatedFunctionVariables : CalculusRule := {rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluated with
  id := "integration.rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluatedFunctionVariables"
  body := .pow (.app1 .cos (.fn "u" (.args [(.var "x")]))) (.var "n")
  result := .var "I1"
  integrals := [("I1", .pow (.app1 .cos (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))) (.var "n"))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "u2") (.app2 .mul (.var "u3") (.var "x"))) (.int (-1))))]) (.args [])]
  independent := ["n", "u0", "u1", "u2", "u3"]
  description := "RUBI 4.7.9 #52 for all functions u(x) that can be written as RUBI says"}

/-- The heads `rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
