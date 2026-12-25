module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Toolkit.RubiProvenance
import OSR.Toolkit.LinearSplitRules
import OSR.SymDeriv

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent : CalculusRule where
  id := "integration.rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent"
  legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:10"
  shape := .antiderivRec
  x := "x"
  body := Toolkit.dxPowerMTimesPowerOfLogarithmTerm (.var "p")
  result := .app2 .add Toolkit.logarithmPowerRaisingBoundaryTerm (.app2 .mul Toolkit.logarithmPowerRaisingCoefficient (.var "I1"))
  integrals := [("I1", Toolkit.dxPowerMTimesLogarithmTermPowerPPlusOne)]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.ne Toolkit.bTimesNTimesPPlusOne (.int 0)]
  priority := 19068
  description := "RUBI 3.1.2 #10: raise the logarithm power by parts"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:10"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#10"}]}

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

def rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator : CalculusRule where
  id := "integration.rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator"
  legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:11"
  shape := .antiderivRec
  x := "x"
  body := .app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "q"))) (.var "m"))
    (Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN (.var "x"))
  result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.app2 .mul (.var "m") (.var "q"))) (Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN (.var "x")))]
  independent := ["a", "b", "c", "d", "m", "n", "p", "q"]
  conditions := []
  priority := 5520
  description := "RUBI 3.1.2 #11: extract d^m without dividing by a power of x"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6", license := some "MIT",
     locator := "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:11"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#11"}]}

end

section
open OSR OSR.Calculus

def rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution : CalculusRule where
  id := "integration.rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m:9"
  x := "x"
  shape := .antiderivSubst
  body := Toolkit.productExpression (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.variableExpression "m")) (Toolkit.powerExpression (Toolkit.aPlusBTimesExpression Toolkit.logarithmOfCTimesX) (Toolkit.variableExpression "p"))
  result := Toolkit.productExpression (Toolkit.productExpression (.int 1) (Toolkit.powerExpression (Toolkit.powerExpression (Toolkit.variableExpression "c") Toolkit.mPlusOneExpression) (.int (-1)))) (Toolkit.variableExpression "I1")
  integrals := [("I1",Toolkit.productExpression (.app1 .exp (Toolkit.productExpression Toolkit.mPlusOneExpression (Toolkit.variableExpression "x"))) (Toolkit.powerExpression (Toolkit.aPlusBTimesExpression (Toolkit.variableExpression "x")) (Toolkit.variableExpression "p")))]
  substs := [("I1",Toolkit.logarithmOfCTimesX)]
  conditions := [.int (Toolkit.variableExpression "m")]
  independent := ["a","b","c","m","p"]
  priority := 2806
  description := "Substitute the logarithm of c*x in an integer-weighted logarithmic integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m:5"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.ne (.var "m") (.int (-1)), .gt (.var "p") (.int (0)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  priority := 2802
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m:6"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.ne (.var "m") (.int (-1)), .gt (.int (-1)) (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  priority := 2803
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology

def Section03_01_02.rubiSourceSection : String := "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p"

/-- `Int[(a + b Log[c x^n])/x, x] := (a + b Log[c x^n])^2/(2 b n)`. -/
def rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm : CalculusRule where
  id := "integration.rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm"
  legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:1"
  shape := .antideriv
  x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "n")) (.int (-1))))
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "n"]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 30
  description := "Antiderivative of (a + b log(c x^n))/x"
  provenance := provenanceFromIntegrationRulesAndRubi s!"{Section03_01_02.rubiSourceSection}:1" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#1"

/-- The heads `rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm.heads : List HeadSemantics := []

/-- `Int[(d x)^m (a + b Log[c x^n]), x] := (d x)^(m+1) (a + b Log[c x^n])/(d (m+1))
- b n (d x)^(m+1)/(d (m+1)^2)` for `m ≠ -1`. -/
def rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm"
  legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:4"
  shape := .antideriv
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 90
  description := "Antiderivative of (d x)^m (a + b log(c x^n))"
  provenance := provenanceFromIntegrationRulesAndRubi s!"{Section03_01_02.rubiSourceSection}:4" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#4"

/-- The heads `rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .eq (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 3700
  description := "RUBI 3.1.2 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:3" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#3"

/-- The heads `rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.2 #10 -/
def rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19068
  description := "RUBI 3.1.2 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:10" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#10"

/-- The heads `rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.2 #7 -/
def rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitution"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app1 .ln (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["c", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19390
  description := "RUBI 3.1.2 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:7" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#7"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.2 #2 -/
def rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution : CalculusRule where
  id := "integration.rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "p")))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19644
  description := "RUBI 3.1.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:2" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#2"

/-- The heads `rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution` uses, with their registered meanings. -/
noncomputable def rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitution.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- (d x)^m = d^m x^m under the integral of (d x)^m/log(c x^n) -/
def rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting : CalculusRule where
  id := "integration.rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["c", "d", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))]
  priority := 4200
  description := "(d x)^m = d^m x^m under the integral of (d x)^m/log(c x^n)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:8" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#8"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.2 #11 -/
def rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting : CalculusRule where
  id := "integration.rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "q"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "q"))) (.var "m")) (.pow (.pow (.var "x") (.app2 .mul (.var "m") (.var "q"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "m") (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "m", "n", "p", "q"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 5520
  description := "RUBI 3.1.2 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:11" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#11"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.2 #5 -/
def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy : CalculusRule where
  id := "integration.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.ne (.var "m") (.int (-1)),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 920
  description := "RUBI 3.1.2 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:5" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#5"

/-- The heads `rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.2 #6 -/
def rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy : CalculusRule where
  id := "integration.rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy"; legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.ne (.var "m") (.int (-1)),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 1720
  description := "RUBI 3.1.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:6" "3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p.m#6"

/-- The heads `rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy` uses, with their registered meanings. -/
noncomputable def rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads : List HeadSemantics := []

end

end OSR.Rubi
