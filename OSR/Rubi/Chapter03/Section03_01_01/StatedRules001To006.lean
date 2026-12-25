module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Toolkit.LinearSplitRules
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology

def Section03_01_01.rubiSourceSection : String := "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p"

/-- `Int[Log[c x^n], x] := x Log[c x^n] - n x`. -/
def rubi03_01_01Rule001LogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi03_01_01Rule001LogOfXPowerClosedForm"; legacyId := some s!"{Section03_01_01.rubiSourceSection}:1"; shape := .antideriv
  x := "x"; body := logarithmOfCoefficientTimesXPower "c" "n"
  result := Toolkit.sumExpression (Toolkit.productExpression Toolkit.variableX (logarithmOfCoefficientTimesXPower "c" "n")) (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (variableExpression "n")) Toolkit.variableX)
  independent := ["c", "n"]; priority := 20
  description := "Antiderivative of log(c x^n)"
  provenance := provenanceFromIntegrationRulesAndRubi s!"{Section03_01_01.rubiSourceSection}:1" "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#1"

end

section
open OSR OSR.Calculus Filter Topology

def Section03_01_01.rubiSourceSectionOfReductionRules : String := "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p"

/-- `a + b log(c x^n)`. -/
abbrev Section03_01_01.aPlusBTimesLogOfCTimesXPowerN : Expr := Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.logarithmExpression (Toolkit.productExpression (Toolkit.variableExpression "c") (.pow Toolkit.variableX (Toolkit.variableExpression "n")))))

/-- `Int[(a + b Log[c x^n])^p, x] := x (a + b Log[c x^n])^p
- b n p Int[(a + b Log[c x^n])^(p - 1), x]` for `p > 0` and `2 p ∈ ℤ`. -/
def rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction"; legacyId := some s!"{Section03_01_01.rubiSourceSectionOfReductionRules}:2"; shape := .antiderivRec
  x := "x"; body := .pow Section03_01_01.aPlusBTimesLogOfCTimesXPowerN (Toolkit.variableExpression "p")
  result := Toolkit.sumExpression (Toolkit.productExpression Toolkit.variableX (.pow Section03_01_01.aPlusBTimesLogOfCTimesXPowerN (Toolkit.variableExpression "p")))
    (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "n")) (Toolkit.variableExpression "p")) (Toolkit.variableExpression "I1"))
  integrals := [("I1", .pow Section03_01_01.aPlusBTimesLogOfCTimesXPowerN (Toolkit.sumExpression (Toolkit.variableExpression "p") (Toolkit.productExpression (.int (-1)) (.int 1))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.gt (Toolkit.variableExpression "p") (.int 0), .int (Toolkit.productExpression (.int 2) (Toolkit.variableExpression "p"))]; priority := 210
  description := "Reduction of (a + b log(c x^n))^p"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi s!"{Section03_01_01.rubiSourceSectionOfReductionRules}:2" "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#2"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.1 #6 -/
def rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .mul (.var "x") (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19323
  description := "RUBI 3.1.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:6" "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#6"

/-- The heads `rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi03_01_01Rule006PowerOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.1.1 #3 -/
def rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 2060
  description := "RUBI 3.1.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:3" "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#3"

/-- The heads `rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.1.1 #5 -/
def rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "n") (.pow (.var "c") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .mul (.var "x") (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.pow (.var "n") (.int (-1))),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203436
  description := "RUBI 3.1.1 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:5" "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#5"

/-- The heads `rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi03_01_01Rule005PowerOfLinearInLogOfXPowerSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
