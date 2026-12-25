module

public import OSR.Core.Calculus
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Toolkit.LinearSplitRules
import OSR.SymDeriv

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

def rubi01_01_01_01Rule015OneOverXClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_01Rule015OneOverXClosedForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:15"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "a") (.pow (.var "x") (.int (-1)))
  result := .app2 .mul (.var "a") (.app1 .ln (.var "x"))
  independent := ["a"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 14
  description := "Constant-weight reciprocal primitive."
  provenance := { method := .derived, sources := [{ name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#15", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

def rubi01_01_01_01Rule016XPowerClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_01Rule016XPowerClosedForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:16"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "a") (.pow (.var "x") (.var "m"))
  result := .app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))
  independent := ["a", "m"]
  conditions := [.ne (.var "m") (.int (-1))]
  priority := 15
  description := "Constant-weight monomial primitive."
  provenance := { method := .derived, sources := [{ name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

def rubi01_01_01_01Rule023LinearPowerClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_01Rule023LinearPowerClosedForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:23"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))
  result := .app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))
  independent := ["a", "b", "c", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 17
  description := "Constant-weight affine power primitive."
  provenance := { method := .derived, sources := [{ name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#23", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
open OSR OSR.Calculus

def rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:2"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p")))]
  conditions := [.eq (.var "a") (.int (0))]
  independent := ["a", "b", "n", "p", "u"]
  priority := 1
  description := "Normalize a binomial or a quotient while carrying its common weight through the residual primitive."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:3"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.var "a") (.var "p")))]
  conditions := [.eq (.var "b") (.int (0))]
  independent := ["a", "b", "n", "p", "u"]
  priority := 2
  description := "Normalize a binomial or a quotient while carrying its common weight through the residual primitive."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:4"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.var "p")))]
  conditions := [.eq (.var "j") (.app2 .mul (.int (2)) (.var "n")), .eq (.var "a") (.int (0))]
  independent := ["a", "b", "c", "j", "n", "p", "u"]
  priority := 3
  description := "Normalize a binomial or a quotient while carrying its common weight through the residual primitive."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:5"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.var "p")))]
  conditions := [.eq (.var "j") (.app2 .mul (.int (2)) (.var "n")), .eq (.var "b") (.int (0))]
  independent := ["a", "b", "c", "j", "n", "p", "u"]
  priority := 4
  description := "Normalize a binomial or a quotient while carrying its common weight through the residual primitive."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:6"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))]
  conditions := [.eq (.var "j") (.app2 .mul (.int (2)) (.var "n")), .eq (.var "c") (.int (0))]
  independent := ["a", "b", "c", "j", "n", "p", "u"]
  priority := 5
  description := "Normalize a binomial or a quotient while carrying its common weight through the residual primitive."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:9"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.var "u") (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "p"))
  result := .app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.var "a") (.var "m")) (.int (-1)))) (.var "I1")
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.var "m") (.var "p"))))]
  conditions := [.int (.var "m"),
    .ne (.var "u") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "m", "p", "u"]
  priority := 8
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:14"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.var "v") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "mm"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n2")))) (.var "m"))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "v") (.pow (.var "c") (.var "m"))) (.pow (.pow (.var "a") (.app2 .mul (.int (2)) (.var "m"))) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.var "m"))) (.var "p")))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int (2))) (.var "c")) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "d"))) (.int (0)), .int (.var "m"), .int (.var "mm"), .eq (.app2 .add (.var "m") (.var "mm")) (.int (0)),
    .ne (.var "u") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "mm") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  independent := ["a", "b", "c", "d", "m", "mm", "n", "n2", "p", "u", "v"]
  priority := 13
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#14", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

def rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase : CalculusRule where
  id := "integration.rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:4"
  shape := .antideriv
  x := "x"
  body := .pow (Toolkit.linearExpression "a" "b") (.var "m")
  result := .app2 .mul (.var "x") Toolkit.aPowerM
  independent := ["a", "b", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .eq (.var "b") (.int 0)]
  priority := 80
  description := "RUBI 1.1.1.1: constant linear power when b=0"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:4"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#4"}]}

def rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase : CalculusRule where
  id := "integration.rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:23"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "c") (.pow (Toolkit.linearExpression "a" "b") (.var "m"))
  result := .app2 .mul (.var "x") (.app2 .mul (.var "c") Toolkit.aPowerM)
  independent := ["a", "b", "c", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .eq (.var "b") (.int 0)]
  priority := 17
  description := "RUBI 1.1.1.1: constant linear power when b=0"
  provenance := {method := .derived, sources := [
    {name := "Rubi", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#23"}]}

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology

def Section01_01_01_01.rubiSourceSection : String := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m"

/-- `Int[1/x, x] := Log[x]`, converted as `1 · x^(-1)`. -/
def rubi01_01_01_01Version4_16Rule001OneOverXClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_01Version4_16Rule001OneOverXClosedForm"; legacyId := some s!"{Section01_01_01_01.rubiSourceSection}:1"; shape := .antideriv
  x := "x"; body := Toolkit.productExpression (.int 1) (reciprocalExpression Toolkit.variableX); result := Toolkit.logarithmExpression Toolkit.variableX; priority := 10
  description := "Antiderivative of 1/x"
  provenance := provenanceFromIntegrationRulesAndRubi s!"{Section01_01_01_01.rubiSourceSection}:1" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#1"

/-- `Int[a, x] := a x` for `a` free of `x`. -/
def rubi01_01_01_01Rule030ConstantClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_01Rule030ConstantClosedForm"; legacyId := some s!"{rubiLocatorIntegrandSimplification}:8"; shape := .antideriv
  x := "x"; body := variableExpression "a"; result := Toolkit.productExpression (variableExpression "a") Toolkit.variableX
  independent := ["a"]; priority := 50
  description := "Antiderivative of a constant"
  provenance := provenanceFromIntegrationRulesAndRubi s!"{rubiLocatorIntegrandSimplification}:8" "9 Miscellaneous/9.1 Integrand simplification rules.m#8"

/-- `Int[x^m, x] := x^(m+1)/(m+1)` for `m ≠ -1`. -/
def rubi01_01_01_01Version4_16Rule002XPowerClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_01Version4_16Rule002XPowerClosedForm"; legacyId := some s!"{Section01_01_01_01.rubiSourceSection}:2"; shape := .antideriv
  x := "x"; body := .pow Toolkit.variableX (variableExpression "m")
  result := Toolkit.productExpression (.pow Toolkit.variableX (exponentPlusOne "m")) (reciprocalExpression (exponentPlusOne "m"))
  independent := ["m"]; conditions := [conditionNotMinusOne "m"]; priority := 70
  description := "Power rule for antiderivatives"
  provenance := provenanceFromIntegrationRulesAndRubi s!"{Section01_01_01_01.rubiSourceSection}:2" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#2"

/-- `Int[(a + b x)^m, x] := (a + b x)^(m+1)/(b (m+1))` for `m ≠ -1`. -/
def rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm"; legacyId := some s!"{Section01_01_01_01.rubiSourceSection}:4"; shape := .antideriv
  x := "x"; body := .pow (Toolkit.sumExpression (variableExpression "a") (Toolkit.productExpression (variableExpression "b") Toolkit.variableX)) (variableExpression "m")
  result := Toolkit.productExpression (.pow (Toolkit.sumExpression (variableExpression "a") (Toolkit.productExpression (variableExpression "b") Toolkit.variableX)) (exponentPlusOne "m")) (reciprocalExpression (Toolkit.productExpression (variableExpression "b") (exponentPlusOne "m")))
  independent := ["a", "b", "m"]; conditions := [conditionNotMinusOne "m",
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]; priority := 80
  description := "Antiderivative of a power of a linear function"
  provenance := provenanceFromIntegrationRulesAndRubi s!"{Section01_01_01_01.rubiSourceSection}:4" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#4"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.1 #11 -/
def rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.app2 .mul (.var "p") (.var "r"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "r"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))))]
  independent := ["u", "e", "m", "a", "r", "b", "s", "p"]
  conditions := [.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)),
    .int (.var "p")]
  priority := 200009
  description := "Rubi 4.17.3.0 1.1.1.1 #11"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#11"

/-- Rubi 4.17.3.0 1.1.1.1 #12 -/
def rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.app2 .mul (.var "p") (.var "r"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "r"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))))]
  independent := ["u", "e", "m", "a", "r", "b", "s", "c", "t", "p"]
  conditions := [.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)),
    .int (.var "p")]
  priority := 200010
  description := "Rubi 4.17.3.0 1.1.1.1 #12"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#12"

/-- Rubi 4.17.3.0 1.1.1.1 #13 -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.app2 .mul (.var "d") (.pow (.var "x") (.var "q")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.app2 .mul (.var "p") (.var "r"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "r"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r")))))) (.var "p"))))]
  independent := ["u", "e", "m", "a", "r", "b", "s", "c", "t", "d", "q", "p"]
  conditions := [.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)),
    .int (.var "p")]
  priority := 200011
  description := "Rubi 4.17.3.0 1.1.1.1 #13"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#13"

/-- Rubi 4.17.3.0 1.1.1.1 #25 -/
def rubi01_01_01_01Rule025XPowerClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_01Rule025XPowerClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:25"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.int (-1)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.int (-1)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.int (-1))))
  independent := ["a", "p"]
  conditions := [.nint (.var "p")]
  priority := 200018
  description := "Rubi 4.17.3.0 1.1.1.1 #25"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#25"

/-- Rubi 4.17.3.0 1.1.1.1 #26 -/
def rubi01_01_01_01Rule026XPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule026XPowerRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:26"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")) (.pow (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))))]
  independent := ["a", "n", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200019
  description := "Rubi 4.17.3.0 1.1.1.1 #26"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#26"

/-- Rubi 4.17.3.0 1.1.1.1 #27 -/
def rubi01_01_01_01Rule027TwoXPowersSubstitution : CalculusRule where
  id := "integration.rubi01_01_01_01Rule027TwoXPowersSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "n") (.pow (.var "a") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.app2 .mul (.int (-1)) (.int 1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))]
  priority := 200020
  description := "Rubi 4.17.3.0 1.1.1.1 #27"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#27"

/-- Rubi 4.17.3.0 1.1.1.1 #28 -/
def rubi01_01_01_01Rule028TwoXPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule028TwoXPowersRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "a") (.app2 .mul (.var "m") (.pow (.var "n") (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.var "m") (.pow (.var "n") (.int (-1)))))))]
  independent := ["m", "a", "n", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.var "n") (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.app2 .mul (.var "p") (.var "m")) (.pow (.var "n") (.int (-1))))]
  priority := 200021
  description := "Rubi 4.17.3.0 1.1.1.1 #28"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#28"

/-- Rubi 4.17.3.0 1.1.1.1 #37 -/
def rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "i") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.var "i") (.var "p"))))))]
  independent := ["u", "a", "m", "b", "i", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "i") (.int 0)]
  priority := 200030
  description := "Rubi 4.17.3.0 1.1.1.1 #37"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#37"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.1 #24 -/
def rubi01_01_01_01Rule024LinearPowerSubstitution : CalculusRule where
  id := "integration.rubi01_01_01_01Rule024LinearPowerSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["c", "a", "b", "u0", "u1", "m"]
  conditions := [.or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 1)),
    .ne (.var "u1") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 200017
  description := "Rubi 4.17.3.0 1.1.1.1 #24"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#24"

/-- RUBI 1.1.1.1 #5 -/
def rubi01_01_01_01Version4_16Rule005LinearPowerSubstitution : CalculusRule where
  id := "integration.rubi01_01_01_01Version4_16Rule005LinearPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:5"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.var "m"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["a", "b", "u0", "u1", "m"]
  conditions := [.or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 1)),
    .ne (.var "u1") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 200038
  description := "RUBI 1.1.1.1 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:5" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#5"

end

end OSR.Rubi
