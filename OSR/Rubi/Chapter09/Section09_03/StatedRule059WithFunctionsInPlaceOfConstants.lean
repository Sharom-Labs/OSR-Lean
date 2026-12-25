module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter09.Section09_03.StatedRule059

@[expose] public section

/-!
# Rubi section 9.3: functions of `x` in place of constants

In RUBI some variables of these rules, such as `u` and `v`, are any expressions.  Here they are
functions of `x`; the rules that these ones generalize have constants in their place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 9.3 #59 for all functions `v(x)` -/
def rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables : CalculusRule := {rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficients with
  id := "integration.rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables"
  body := .app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "v" (.args [(.var "x")])) (.int 2)))) (.int (-1)))
  integrals := [("I1", .app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.int (-1))))) (.int (-1)))), ("I2", .app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.fn "v" (.args [(.var "x")])) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.int (-1))))) (.int (-1))))]
  independent := ["a", "b"]
  description := "RUBI 9.3 #59 for all functions v(x)"}

/-- The heads `rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables` uses, with their registered meanings.
-/
def rubi09_03Rule059OneOverQuadraticBinomialInFunctionExpansionAnyCoefficientsFunctionVariables.heads : List HeadSemantics := []

end OSR.Rubi
