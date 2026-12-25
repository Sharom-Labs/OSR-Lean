import OSRExport.StandardForm

/-!
# The exported form of sums and derivatives

`OSRExport.standardForm` gives `arith1#sum` and `calculus1#diff` the form of their content dictionaries, and
`OSRExport.ofStandardForm` undoes it.
-/

namespace OSRTest.StandardForm

open Lean OSR OSRExport

def v (n : String) : Json := Json.mkObj [("kind", "OMV"), ("name", n)]
def lam (x : String) (b : Json) : Json := Json.mkObj [("kind", "OMBIND"),
  ("binder", Expr.openMathSymbolJson ⟨"fns1", "lambda"⟩), ("variables", Json.arr #[v x]), ("object", b)]

/-- `Σ_{k = a}^{b} k`, and `d/dx x²` at `t`, as a rule writes them. -/
def aSum : OSR.Expr := .bind sumSymbol "k" (.cons (.var "k") .nil) (.cons (.var "a") (.cons (.var "b") .nil))
def aDiff : OSR.Expr := .bind derivativeSymbol "x" (.cons (.pow (.var "x") (.int 2)) .nil) (.cons (.var "t") .nil)

#guard aSum.toOpenMathJson == Expr.openMathApplicationJson sumSymbol [lam "k" (v "k"), v "a", v "b"]
#guard standardForm aSum.toOpenMathJson ==
  Expr.openMathApplicationJson sumSymbol [Expr.openMathApplicationJson integerIntervalSymbol [v "a", v "b"], lam "k" (v "k")]
#guard standardForm aDiff.toOpenMathJson ==
  Json.mkObj [("kind", "OMA"), ("applicant", Expr.openMathApplicationJson derivativeSymbol [lam "x" (OSR.Expr.pow (.var "x") (.int 2)).toOpenMathJson]),
    ("arguments", Json.arr #[v "t"])]

/-- One inside the other: the derivative of a sum, at a point that is a sum. -/
def nested : OSR.Expr := .bind derivativeSymbol "x" (.cons aSum .nil) (.cons (.app2 .add aSum aDiff) .nil)
#guard ofStandardForm (standardForm nested.toOpenMathJson) == nested.toOpenMathJson
#guard standardForm nested.toOpenMathJson != nested.toOpenMathJson

-- The pattern `diff(λx. u)` of the rules for derivatives stays as it is, and so does a sum without a bound variable.
#guard standardForm (Expr.openMathApplicationJson derivativeSymbol [lam "x" (v "x")]) == Expr.openMathApplicationJson derivativeSymbol [lam "x" (v "x")]
#guard standardForm (Expr.openMathApplicationJson sumSymbol [v "f", v "a", v "b"]) == Expr.openMathApplicationJson sumSymbol [v "f", v "a", v "b"]

#guard standardSymbols [sumSymbol, derivativeSymbol] == [sumSymbol, derivativeSymbol, integerIntervalSymbol]
#guard standardSymbols [derivativeSymbol] == [derivativeSymbol]

end OSRTest.StandardForm
