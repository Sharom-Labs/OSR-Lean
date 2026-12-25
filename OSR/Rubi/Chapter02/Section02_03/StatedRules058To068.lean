module

public import OSR.Heads.Hypergeometric2F1
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 2.3 Miscellaneous exponentials: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 2.3 #51 -/
def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:51"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))), (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.int 1)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))])))
  independent := ["G", "h", "f", "g", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.gt (.int 0) (.var "p")) (.gt (.var "a") (.int 0)),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "G") (.int 1),
    .ne (.var "F") (.int 1)]
  priority := 203368
  description := "RUBI 2.3 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:51" "2 Exponentials/2.3 Miscellaneous exponentials.m#51"

/-- The heads `rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- RUBI 2.3 #51 for `p` and `g h Log[G]/(d e Log[F])` that are not integers. -/
def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:51"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))), (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.int 1)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))])))
  independent := ["G", "h", "f", "g", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.gt (.int 0) (.var "p")) (.gt (.var "a") (.int 0)),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "G") (.int 1),
    .ne (.var "F") (.int 1),
    .nint (.var "p"),
    .nint (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))]
  priority := 203368
  description := "RUBI 2.3 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:51" "2 Exponentials/2.3 Miscellaneous exponentials.m#51"

/-- The heads `rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate.heads : List HeadSemantics := rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm.heads

/-- RUBI 2.3 #56 -/
def rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:56"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))), (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.int 1)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))])))
  independent := ["G", "h", "f", "g", "H", "t", "r", "s", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.nint (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))) (.gt (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "F") (.int 1),
    .defined (.app1 .ln (.var "G")),
    .defined (.app1 .ln (.var "H"))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))]
  priority := 203375
  description := "RUBI 2.3 #56"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:56" "2 Exponentials/2.3 Miscellaneous exponentials.m#56"

/-- The heads `rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- RUBI 2.3 #56 for `b/a > 0` and a positive second parameter. -/
def rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:56"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))), (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.int 1)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))])))
  independent := ["G", "h", "f", "g", "H", "t", "r", "s", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "t") (.int 0),
    .ne (.var "s") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "G") (.int 1),
    .ne (.var "H") (.int 1),
    .ne (.var "F") (.int 1),
    .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.int 0)]
  priority := 203375
  description := "RUBI 2.3 #56"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:56" "2 Exponentials/2.3 Miscellaneous exponentials.m#56"

/-- The heads `rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate.heads : List HeadSemantics := rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm.heads

/-- RUBI 2.3 #57 -/
def rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:57"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.var "a") (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))), (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.int 1)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))])))
  independent := ["G", "h", "f", "g", "H", "t", "r", "s", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.or (.nint (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))) (.gt (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "F") (.int 1),
    .defined (.app1 .ln (.var "G")),
    .defined (.app1 .ln (.var "H"))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))]
  priority := 203376
  description := "RUBI 2.3 #57"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:57" "2 Exponentials/2.3 Miscellaneous exponentials.m#57"

/-- The heads `rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1]

/-- RUBI 2.3 #57 for `a > 0` and a positive second parameter. -/
def rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:57"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.var "a") (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))), (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.int 1)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))])))
  independent := ["G", "h", "f", "g", "H", "t", "r", "s", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "t") (.int 0),
    .ne (.var "s") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "G") (.int 1),
    .ne (.var "H") (.int 1),
    .ne (.var "F") (.int 1),
    .gt (.var "a") (.int 0),
    .gt (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.int 0)]
  priority := 203376
  description := "RUBI 2.3 #57"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:57" "2 Exponentials/2.3 Miscellaneous exponentials.m#57"

/-- The heads `rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormNondegenerate.heads : List HeadSemantics := rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm.heads

end

end OSR.Rubi
