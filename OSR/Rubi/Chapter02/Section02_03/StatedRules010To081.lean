module

public import OSR.Heads.Erfi
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 2.3 Miscellaneous exponentials: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 2.3 #9 -/
def rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:9"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "F") (.var "a")) (.app2 .root (.const .pi) (.int 2))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .mul (.var "b") (.app1 .ln (.var "F"))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .root (.app2 .mul (.var "b") (.app1 .ln (.var "F"))) (.int 2))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d"]
  conditions := [.ne (.app2 .root (.app2 .mul (.var "b") (.app1 .ln (.var "F"))) (.int 2)) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203320
  description := "RUBI 2.3 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:9" "2 Exponentials/2.3 Miscellaneous exponentials.m#9"

/-- The heads `rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 2.3 #10 -/
def rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:10"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "F") (.var "a")) (.app2 .root (.const .pi) (.int 2))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d"]
  conditions := [.gt (.int 0) (.var "b"),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203321
  description := "RUBI 2.3 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:10" "2 Exponentials/2.3 Miscellaneous exponentials.m#10"

/-- The heads `rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 2.3 #10 for `b ln(F) < 0`. -/
def rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:10"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "F") (.var "a")) (.app2 .root (.const .pi) (.int 2))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d"]
  conditions := [.gt (.int 0) (.var "b"),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.int 0) (.app2 .mul (.var "b") (.app1 .ln (.var "F")))]
  priority := 203321
  description := "RUBI 2.3 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:10" "2 Exponentials/2.3 Miscellaneous exponentials.m#10"

/-- The heads `rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormNondegenerate.heads : List HeadSemantics := rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedForm.heads

/-- RUBI 2.3 #66 -/
def rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:66"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2)) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.var "x") (.int (-1))))]))) (.pow (.app2 .mul (.int 4) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.var "x") (.int (-1))))]))) (.pow (.app2 .mul (.int 4) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1)))))
  independent := ["F", "a", "b"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203389
  description := "RUBI 2.3 #66"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:66" "2 Exponentials/2.3 Miscellaneous exponentials.m#66"

/-- The heads `rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 2.3 #66 for `a ln(F) < 0` and `b ln(F) < 0`. -/
def rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:66"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2)) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.var "x") (.int (-1))))]))) (.pow (.app2 .mul (.int 4) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.var "x") (.int (-1))))]))) (.pow (.app2 .mul (.int 4) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1)))))
  independent := ["F", "a", "b"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.int 0) (.app2 .mul (.var "a") (.app1 .ln (.var "F"))),
    .gt (.int 0) (.app2 .mul (.var "b") (.app1 .ln (.var "F")))]
  priority := 203389
  description := "RUBI 2.3 #66"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:66" "2 Exponentials/2.3 Miscellaneous exponentials.m#66"

/-- The heads `rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormNondegenerate.heads : List HeadSemantics := rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedForm.heads

end

end OSR.Rubi
