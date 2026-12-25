module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3List: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.3.3 #2 -/
def rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["m", "n", "a"]
  conditions := []
  priority := 207335
  description := "RUBI 7.3.3 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:2" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#2"

/-- The heads `rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting` uses. -/
noncomputable def rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #4 -/
def rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["m", "n", "a"]
  conditions := []
  priority := 207336
  description := "RUBI 7.3.3 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:4" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#4"

/-- The heads `rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting` uses. -/
noncomputable def rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #50 -/
def rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:50"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "n", "a"]
  conditions := []
  priority := 207339
  description := "RUBI 7.3.3 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:50" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#50"

/-- The heads `rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #51 -/
def rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:51"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "n", "a"]
  conditions := []
  priority := 207340
  description := "RUBI 7.3.3 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:51" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#51"

/-- The heads `rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #52 -/
def rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm : CalculusRule where
  id := "integration.rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:52"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0),
    .eq (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "p") (.int (-1))]
  priority := 207341
  description := "RUBI 7.3.3 #52"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:52" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#52"

/-- The heads `rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm` uses. -/
noncomputable def rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #53 -/
def rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting : CalculusRule where
  id := "integration.rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.pow (.var "d") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "x") (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  independent := ["u", "c", "d", "p", "n", "a"]
  conditions := [.int (.var "p"),
    .ne (.var "d") (.int 0)]
  priority := 207342
  description := "RUBI 7.3.3 #53"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:53" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#53"

/-- The heads `rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting` uses. -/
noncomputable def rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #55 -/
def rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:55"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .or (.int (.var "n")) (.gt (.var "c") (.int 0))]
  priority := 207344
  description := "RUBI 7.3.3 #55"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:55" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#55"

/-- The heads `rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
