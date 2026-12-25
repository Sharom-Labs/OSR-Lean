module

public import OSR.HeadSemantics
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
public import OSR.Rubi.Chapter03.Section03_05.StatedRules020To040AndUnreleasedRules041To043
public import OSR.Rubi.Chapter03.Section03_05.StatedRules004To044AndUnreleasedRules041To043

@[expose] public section

/-!
# Rubi section 3.5: functions of `x` in place of constants

In RUBI some variables of these rules, such as `u` and `v`, are any expressions.  Here they are
functions of `x`; the rules that these ones generalize have constants in their place.
-/

namespace OSR.Rubi

open OSR OSR.Calculus

/-- RUBI 3.5 #25 for all functions `u(x)` -/
def rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealFormFunctionVariables : CalculusRule := {rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm with
  id := "integration.rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealFormFunctionVariables"
  body := .app2 .mul (.app2 .add (.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1)))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))]
  independent := ["d", "m", "e", "c", "n", "r", "a", "b", "q"]
  description := "RUBI 3.5 #25 for all functions u(x)"}

/-- The heads `rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealFormFunctionVariables` uses, with their registered meanings. -/
def rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealFormFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 3.5 #25 for all functions `u(x)` -/
def rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionFunctionVariables : CalculusRule := {rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction with
  id := "integration.rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionFunctionVariables"
  body := .app2 .mul (.app2 .add (.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1)))
  integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))]
  independent := ["d", "m", "e", "c", "n", "r", "a", "b", "q"]
  description := "RUBI 3.5 #25 for all functions u(x)"}

/-- The heads `rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionFunctionVariables` uses, with their registered meanings. -/
def rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 3.5 #41 for all functions `u(x)` -/
def rubi03_05Rule041ExpOfLogOfFunctionRewritingFunctionVariables : CalculusRule := {rubi03_05Rule041ExpOfLogOfFunctionRewriting with
  id := "integration.rubi03_05Rule041ExpOfLogOfFunctionRewritingFunctionVariables"
  body := .pow (.var "f") (.app2 .mul (.var "a") (.app1 .ln (.fn "u" (.args [(.var "x")]))))
  result := .var "I1"
  integrals := [("I1", .pow (.fn "u" (.args [(.var "x")])) (.app2 .mul (.var "a") (.app1 .ln (.var "f"))))]
  conditions := [.defined (.app1 .ln (.var "f"))]
  independent := ["f", "a"]
  description := "RUBI 3.5 #41 for all functions u(x)"}

/-- The heads `rubi03_05Rule041ExpOfLogOfFunctionRewritingFunctionVariables` uses, with their registered meanings. -/
def rubi03_05Rule041ExpOfLogOfFunctionRewritingFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 3.5 #41 for all functions `u(x)` -/
def rubi03_05Rule041ExpOfLogOfFunctionRewritingIntegerExponentFunctionVariables : CalculusRule := {rubi03_05Rule041ExpOfLogOfFunctionRewriting with
  id := "integration.rubi03_05Rule041ExpOfLogOfFunctionRewritingIntegerExponentFunctionVariables"
  body := .pow (.var "f") (.app2 .mul (.var "a") (.app1 .ln (.fn "u" (.args [(.var "x")]))))
  result := .var "I1"
  integrals := [("I1", .pow (.fn "u" (.args [(.var "x")])) (.app2 .mul (.var "a") (.app1 .ln (.var "f"))))]
  conditions := [.defined (.app1 .ln (.var "f")), .int (.app2 .mul (.var "a") (.app1 .ln (.var "f")))]
  independent := ["f", "a"]
  description := "RUBI 3.5 #41 for all functions u(x)"}

/-- The heads `rubi03_05Rule041ExpOfLogOfFunctionRewritingIntegerExponentFunctionVariables` uses, with their registered meanings. -/
def rubi03_05Rule041ExpOfLogOfFunctionRewritingIntegerExponentFunctionVariables.heads : List HeadSemantics := []

/-- RUBI 3.5 #20 for all functions `u(x)` that can be written as RUBI says -/
def rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables : CalculusRule := {rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluated with
  id := "integration.rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables"
  body := .app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.fn "u" (.args [(.var "x")])) (.int 2)))))
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2)))) (.int 2))))))]
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.app2 .mul (.var "u2") (.pow (.var "x") (.int 2))))]) (.args [])]
  independent := ["d", "e", "f", "u0", "u1", "u2"]
  description := "RUBI 3.5 #20 for all functions u(x) that can be written as RUBI says"}

/-- The heads `rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables.heads : List HeadSemantics := [OSR.Heads.rewrites]

end OSR.Rubi
