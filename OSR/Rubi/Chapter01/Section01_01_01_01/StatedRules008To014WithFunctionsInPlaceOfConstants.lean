module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules007To022AndVersion4_16Rule003

@[expose] public section

/-!
# Rubi section 1.1.1.1: functions of `x` in place of constants

In RUBI some variables of these rules, such as `u` and `v`, are any expressions.  Here they are
functions of `x`; the rules that these ones generalize have constants in their place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.1.1.1 #14 for all functions `u(x)` and `v(x)` -/
def rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables : CalculusRule := {rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.fn "v" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "mm"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n2")))) (.var "m"))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.fn "v" (.args [(.var "x")])) (.pow (.var "c") (.var "m"))) (.pow (.pow (.var "a") (.app2 .mul (.int 2) (.var "m"))) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.var "m"))) (.var "p")))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0), .int (.var "m"), .eq (.app2 .add (.var "m") (.var "mm")) (.int 0), .ne (.var "a") (.int 0)]
  independent := ["a", "b", "n", "mm", "c", "d", "n2", "m", "p"]
  description := "RUBI 1.1.1.1 #14 for all functions u(x) and v(x)"}

/-- The heads `rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 1.1.1.1 #8 for all functions `u(x)` and `Px(x)`, and an exponent `q` that is equal to `p` -/
def rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables : CalculusRule := {rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated with
  id := "integration.rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables"
  body := .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "q")))]
  conditions := [.eq (.var "p") (.var "q")]
  independent := ["p", "q"]
  description := "RUBI 1.1.1.1 #8 for all functions u(x) and Px(x), and an exponent q that is equal to p"}

/-- The heads `rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables` uses, with their registered meanings. -/
def rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables.heads : List HeadSemantics := []

end OSR.Rubi
