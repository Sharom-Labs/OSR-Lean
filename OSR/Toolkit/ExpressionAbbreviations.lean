module

public import Mathlib.Basic.Real.Basic
public import OSR.Core.Rule

@[expose] public section
noncomputable section

/-!
# Short names for expressions that many rules use

The statements of rules and the lemmas about them write these terms often.  Each has one definition, here.
`xSquared` is the term `x ^ 2`, not its value.
-/

namespace OSR.Toolkit

open OSR

abbrev sumExpression (a b : Expr) : Expr := .app2 .add a b

abbrev productExpression (a b : Expr) : Expr := .app2 .mul a b

abbrev aPlusBTimesExpression (u : Expr) := sumExpression (.var "a") (productExpression (.var "b") u)

def conditionCosineOfENonzero : Condition := .ne (.app1 .cos (.var "e")) (.int 0)

def conditionFIsZero : Condition := .eq (.var "f") (.int 0)

def eOverGPowerM : Expr := .pow (.app2 .mul (.var "e") (.pow (.var "g") (.int (-1)))) (.var "m")

def ePlusFTimesValue (env : String → ℝ) (w : ℝ) := env "e" + env "f"*w

abbrev exponentialExpression := Expr.app1 .exp

abbrev integerNegativeOne : Expr := .int (-1)

def integrationRulesRepository : String := "OpenSymbolicRules/Integration"

def integrationRulesRevision : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def linearCPlusDTimesX : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))

abbrev logarithmExpression (e : Expr) : Expr := .app1 .ln e

abbrev powerExpression (a b : Expr) : Expr := .pow a b

def provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := integrationRulesRepository, locator := legacy, revision := some integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

abbrev reciprocalExpression (e : Expr) : Expr := .pow e (.int (-1))

def reciprocalOfCPowerP : Expr :=
  .app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))

abbrev sineExpression (e : Expr) : Expr := .app1 .sin e

abbrev variableExpression (s : String) : Expr := .var s

abbrev variableX : Expr := .var "x"

abbrev xPowerN : Expr := .pow (.var "x") (.var "n")

end OSR.Toolkit
