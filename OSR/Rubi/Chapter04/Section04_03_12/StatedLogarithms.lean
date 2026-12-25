module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.3.12: logarithms with an absolute value for ℝ, and off the branch cut for ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.12 #3, for both signs of the argument of the logarithm -/
def rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAbsoluteValueForm : CalculusRule where
  id := "integration.rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAbsoluteValueForm"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .tan (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app1 .ln (.app1 .abs (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 4050
  description := "RUBI 4.3.12 #3, for both signs of the argument of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:3" "4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n.m#3"

/-- The heads `rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAbsoluteValueForm` uses, with their registered meanings. -/
noncomputable def rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- RUBI 4.3.12 #3, off the branch cut of the logarithm -/
def rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .tan (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app1 .ln (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))]
  priority := 4050
  description := "RUBI 4.3.12 #3, off the branch cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:3" "4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n.m#3"

/-- The heads `rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.3.12 #4, for both signs of the argument of the logarithm -/
def rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAbsoluteValueForm : CalculusRule where
  id := "integration.rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAbsoluteValueForm"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .cot (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app1 .abs (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 10603
  description := "RUBI 4.3.12 #4, for both signs of the argument of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:4" "4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n.m#4"

/-- The heads `rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAbsoluteValueForm` uses, with their registered meanings. -/
noncomputable def rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- RUBI 4.3.12 #4, off the branch cut of the logarithm -/
def rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .cot (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))]
  priority := 10603
  description := "RUBI 4.3.12 #4, off the branch cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:4" "4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n.m#4"

/-- The heads `rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
