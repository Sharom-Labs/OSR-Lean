module

public import OSR.Heads.Hypergeometric2F1
public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.7 F^(c (a+b x)) trig(d+e x)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.7 #19 -/
def rubi04_07_07Rule021ExpTimesSecPowerClosedForm : CalculusRule where
  id := "integration.rubi04_07_07Rule021ExpTimesSecPowerClosedForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sec (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "k") (.const .pi))) (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "k")) (.var "n")) (.const .pi)))) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "e")) (.var "n")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.var "n"), (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "k")) (.const .pi)))) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))])))
  independent := ["F", "c", "a", "b", "d", "k", "e", "n"]
  conditions := [.int (.app2 .mul (.int 4) (.var "k")),
    .int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "k") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205694
  description := "RUBI 4.7.7 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:19" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#19"

/-- The heads `rubi04_07_07Rule021ExpTimesSecPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule021ExpTimesSecPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.hypergeometric2F1]

/-- RUBI 4.7.7 #19 for `n < 0` and `n/2 - i b c Log[F]/(2 e)` that is not `0, -1, -2, …`. -/
def rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sec (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "k") (.const .pi))) (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "k")) (.var "n")) (.const .pi)))) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "e")) (.var "n")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.var "n"), (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "k")) (.const .pi)))) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))])))
  independent := ["F", "c", "a", "b", "d", "k", "e", "n"]
  conditions := [.int (.app2 .mul (.int 4) (.var "k")),
    .int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "k") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.int 0) (.var "n"),
    .or (.nint (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))) (.gt (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.int 0))]
  priority := 205694
  description := "RUBI 4.7.7 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:19" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#19"

/-- The heads `rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate.heads : List HeadSemantics := rubi04_07_07Rule021ExpTimesSecPowerClosedForm.heads

/-- RUBI 4.7.7 #20 -/
def rubi04_07_07Rule022ExpTimesSecPowerClosedForm : CalculusRule where
  id := "integration.rubi04_07_07Rule022ExpTimesSecPowerClosedForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "e")) (.var "n")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.var "n"), (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))])))
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205695
  description := "RUBI 4.7.7 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:20" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#20"

/-- The heads `rubi04_07_07Rule022ExpTimesSecPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule022ExpTimesSecPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.hypergeometric2F1]

/-- RUBI 4.7.7 #20 for `n < 0` and `n/2 - i b c Log[F]/(2 e)` that is not `0, -1, -2, …`. -/
def rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "e")) (.var "n")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.var "n"), (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))])))
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.int 0) (.var "n"),
    .or (.nint (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))) (.gt (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.int 0))]
  priority := 205695
  description := "RUBI 4.7.7 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:20" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#20"

/-- The heads `rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate.heads : List HeadSemantics := rubi04_07_07Rule022ExpTimesSecPowerClosedForm.heads

/-- RUBI 4.7.7 #21 -/
def rubi04_07_07Rule023ExpTimesCscPowerClosedForm : CalculusRule where
  id := "integration.rubi04_07_07Rule023ExpTimesCscPowerClosedForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .csc (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "k") (.const .pi))) (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "k")) (.var "n")) (.const .pi)))) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "e")) (.var "n")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.var "n"), (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "k")) (.const .pi))) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))])))
  independent := ["F", "c", "a", "b", "d", "k", "e", "n"]
  conditions := [.int (.app2 .mul (.int 4) (.var "k")),
    .int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "k") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205696
  description := "RUBI 4.7.7 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:21" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#21"

/-- The heads `rubi04_07_07Rule023ExpTimesCscPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.hypergeometric2F1]

/-- RUBI 4.7.7 #21 for `n < 0` and `n/2 - i b c Log[F]/(2 e)` that is not `0, -1, -2, …`. -/
def rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .csc (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "k") (.const .pi))) (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "k")) (.var "n")) (.const .pi)))) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "e")) (.var "n")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.var "n"), (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "k")) (.const .pi))) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))])))
  independent := ["F", "c", "a", "b", "d", "k", "e", "n"]
  conditions := [.int (.app2 .mul (.int 4) (.var "k")),
    .int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "k") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.int 0) (.var "n"),
    .or (.nint (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))) (.gt (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.int 0))]
  priority := 205696
  description := "RUBI 4.7.7 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:21" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#21"

/-- The heads `rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate.heads : List HeadSemantics := rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads

/-- RUBI 4.7.7 #22 -/
def rubi04_07_07Rule024ExpTimesCscPowerClosedForm : CalculusRule where
  id := "integration.rubi04_07_07Rule024ExpTimesCscPowerClosedForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:22"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "e")) (.var "n")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.var "n"), (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))])))
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 205697
  description := "RUBI 4.7.7 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:22" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#22"

/-- The heads `rubi04_07_07Rule024ExpTimesCscPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule024ExpTimesCscPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.hypergeometric2F1]

/-- RUBI 4.7.7 #22 for `n < 0` and `n/2 - i b c Log[F]/(2 e)` that is not `0, -1, -2, …`. -/
def rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:22"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "e")) (.var "n")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.var "n"), (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))), (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))])))
  independent := ["F", "c", "a", "b", "d", "e", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.int 0) (.var "n"),
    .or (.nint (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))) (.gt (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.int 0))]
  priority := 205697
  description := "RUBI 4.7.7 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:22" "4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n.m#22"

/-- The heads `rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate.heads : List HeadSemantics := rubi04_07_07Rule024ExpTimesCscPowerClosedForm.heads

end

end OSR.Rubi
