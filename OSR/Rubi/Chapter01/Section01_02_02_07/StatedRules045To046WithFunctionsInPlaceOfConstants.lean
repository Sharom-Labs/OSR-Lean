module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules045To046

@[expose] public section

/-!
# Rubi section 1.2.2.7: functions of `x` that RUBI writes differently

In RUBI some variables of these rules, such as `u` and `v`, are expressions in `x`, and the result has
them in a written-out form such as `a + b x`.  Here they are functions of `x`, with the condition
`osr1#rewrites` that they have the values of that form.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 1.2.2.7 #45 for all functions `Px(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated with
  id := "integration.rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "r")) (.fn "Qx" (.args [(.var "x")]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "Px" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .mul (.pow (.var "x") (.var "r")) (.fn "Qx" (.args [(.var "x")])))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["d", "e", "q", "a", "b", "c", "p", "r"]
  description := "RUBI 1.2.2.7 #45 for all functions Px(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

/-- RUBI 1.2.2.7 #46 for all functions `Px(x)` that can be written as RUBI says, where `x ≠ 0` -/
def rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluatedFunctionVariables : CalculusRule := {rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated with
  id := "integration.rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluatedFunctionVariables"
  body := .app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "r")) (.fn "Qx" (.args [(.var "x")]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .add (.fn "Px" (.args [(.var "x")])) (.app2 .div (.int 0) (.var "x"))), (.app2 .mul (.pow (.var "x") (.var "r")) (.fn "Qx" (.args [(.var "x")])))]) (.args [])]
  excluded := [(.var "x")]
  independent := ["d", "e", "q", "a", "c", "p", "r"]
  description := "RUBI 1.2.2.7 #46 for all functions Px(x) that can be written as RUBI says, where x is not 0"}

/-- The heads `rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
