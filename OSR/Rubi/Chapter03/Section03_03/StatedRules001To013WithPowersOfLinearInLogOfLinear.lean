module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

def rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator : CalculusRule where
  id := "integration.rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator"
  legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:2"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.pow (Toolkit.linearExpression "f" "g") (.var "q")) (Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN (Toolkit.linearExpression "d" "e"))
  result := .app2 .mul (.pow (Toolkit.quotientOfVariables "e" "g") (.var "q")) (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (Toolkit.linearExpression "d" "e") (.var "q")) (Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN (Toolkit.linearExpression "d" "e")))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19645
  description := "RUBI 3.3 #2: extract the proportionality constant without dividing by d"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:2"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#2"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction : CalculusRule where
  id := "integration.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:6"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.pow (.var "g") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1)))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n"]
  priority := 2924
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction.heads : List HeadSemantics := []

def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReduction : CalculusRule where
  id := "integration.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:7"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int (1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int (1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (0)), .ne (.var "q") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "q"]
  priority := 2925
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#7", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction : CalculusRule where
  id := "integration.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:8"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.pow (.var "g") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1)))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p"]
  priority := 2926
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#8", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction.heads : List HeadSemantics := []

def rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction : CalculusRule where
  id := "integration.rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "q") (.int (1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int (1)))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (0)), .gt (.int (-1)) (.var "p"), .gt (.var "q") (.int (0)),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  priority := 2930
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #9 -/
def rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction : CalculusRule where
  id := "integration.rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.pow (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 11896
  description := "RUBI 3.3 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:9" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#9"

/-- The heads `rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #1 -/
def rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19003
  description := "RUBI 3.3 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:1" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #2 -/
def rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19645
  description := "RUBI 3.3 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:2" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#2"

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology

/-- integration.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy -/
def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy : CalculusRule where
  id := "integration.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "q") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 530
  description := "integration.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:7" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#7"

/-- The heads `rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads : List HeadSemantics := []

/-- integration.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy -/
def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy : CalculusRule where
  id := "integration.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.pow (.var "g") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1)))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 650
  description := "integration.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:6" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#6"

/-- The heads `rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy.heads : List HeadSemantics := []

/-- integration.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy -/
def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy : CalculusRule where
  id := "integration.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.var "g") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1)))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 660
  description := "integration.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:8" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#8"

/-- The heads `rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy.heads : List HeadSemantics := []

/-- Split log(c (d + e x)) for c d > 0 -/
def rubi03_03Rule004LinearInLogOfLinearOverXReduction : CalculusRule where
  id := "integration.rubi03_03Rule004LinearInLogOfLinearOverXReduction"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.var "d"))))) (.app1 .ln (.var "x"))) (.app2 .mul (.var "b") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1)))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.gt (.app2 .mul (.var "c") (.var "d")) (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 720
  description := "Split log(c (d + e x)) for c d > 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:4" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#4"

/-- The heads `rubi03_03Rule004LinearInLogOfLinearOverXReduction` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule004LinearInLogOfLinearOverXReduction.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.3 #12 -/
def rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy : CalculusRule where
  id := "integration.rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int 1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 2100
  description := "RUBI 3.3 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:12" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#12"

/-- The heads `rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.heads : List HeadSemantics := []

end

section
open Calculus

/-- RUBI 3.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 5 (OSR legacy ID). -/
def rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution : CalculusRule where
  id := "integration.rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution"
  legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:5"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .ln (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.sumExpression (Toolkit.variableExpression "d") (Toolkit.productExpression (Toolkit.variableExpression "e") (Toolkit.variableExpression "x"))))))) (Toolkit.powerExpression
    (Toolkit.sumExpression (Toolkit.variableExpression "f") (Toolkit.productExpression (Toolkit.variableExpression "g") (Toolkit.variableExpression "x"))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.variableExpression "g") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .ln (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "c")
    (Toolkit.variableExpression "e")) (Toolkit.variableExpression "x")) (Toolkit.powerExpression (Toolkit.variableExpression "g") (Toolkit.integerExpression (-1)))))))) (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression (-1)))))]
  substs := [("osrIntegral1", (Toolkit.sumExpression (Toolkit.variableExpression "f") (Toolkit.productExpression (Toolkit.variableExpression "g") (Toolkit.variableExpression "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "e") (Toolkit.variableExpression "f")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d")) (Toolkit.variableExpression "g"))) (Toolkit.integerExpression 0)), (.eq (Toolkit.sumExpression (Toolkit.variableExpression
    "g") (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "e") (Toolkit.variableExpression "f")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d")) (Toolkit.variableExpression "g"))))) (Toolkit.integerExpression 0))]
  priority := 102902
  description := "RUBI 3.3, source rule 5 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:5"
    "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#5" "4.16.1"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.3 #10 -/
def rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction : CalculusRule where
  id := "integration.rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["f", "g", "q", "a", "b", "c", "d", "e", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "q") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "p")),
    .int (.app2 .mul (.int 2) (.var "q")),
    .or (.or (.nint (.var "q")) (.ge (.int 0) (.var "q"))) (.eq (.var "p") (.int 2)),
    .or (.or (.nint (.var "q")) (.ge (.int 0) (.var "q"))) (.ne (.var "q") (.int 1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203624
  description := "RUBI 3.3 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:10" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#10"

/-- The heads `rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.heads : List HeadSemantics := []

/-- RUBI 3.3 #11 -/
def rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated : CalculusRule where
  id := "integration.rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int (-1)))))]
  independent := ["f", "g", "q", "a", "b", "c", "d", "e", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 203625
  description := "RUBI 3.3 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:11" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#11"

/-- RUBI 3.3 #13 -/
def rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated : CalculusRule where
  id := "integration.rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))))]
  independent := ["f", "g", "q", "a", "b", "c", "d", "e", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 203627
  description := "RUBI 3.3 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:13" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#13"

end

end OSR.Rubi
