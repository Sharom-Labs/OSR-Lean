module

public import OSR.Heads.ExpIntegralEi
public import OSR.Heads.IncompleteGamma
public import OSR.Heads.ProductLog
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.9 Product logarithm function: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.9 #14 -/
def rubi08_09Rule014OneOverProductOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule014OneOverProductOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))) (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))])) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))]
  priority := 208055
  description := "RUBI 8.9 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:14" "8 Special functions/8.9 Product logarithm function.m#14"

/-- The heads `rubi08_09Rule014OneOverProductOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule014OneOverProductOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.productLog, OSR.Heads.expIntegralEi]

/-- RUBI 8.9 #18 -/
def rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "p") (.int 1)), (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))])) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.int (-1))))
  independent := ["c", "a", "b", "p", "d"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))]
  priority := 208059
  description := "RUBI 8.9 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:18" "8 Special functions/8.9 Product logarithm function.m#18"

/-- The heads `rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.productLog, OSR.Heads.incompleteGamma]

/-- RUBI 8.9 #18 for `c < 0` and `p` that is not an integer. -/
def rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormNondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "p") (.int 1)), (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))])) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.int (-1))))
  independent := ["c", "a", "b", "p", "d"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.int 0) (.var "c"),
    .nint (.var "p")]
  priority := 208059
  description := "RUBI 8.9 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:18" "8 Special functions/8.9 Product logarithm function.m#18"

/-- The heads `rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormNondegenerate.heads : List HeadSemantics := rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm.heads

/-- RUBI 8.9 #23 -/
def rubi08_09Rule023PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule023PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:23"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))]))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1))))
  independent := ["a", "n", "p", "d"]
  conditions := [.int (.var "p"),
    .eq (.app2 .mul (.var "n") (.var "p")) (.int (-1)),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))]
  priority := 208064
  description := "RUBI 8.9 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:23" "8 Special functions/8.9 Product logarithm function.m#23"

/-- The heads `rubi08_09Rule023PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule023PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.productLog, OSR.Heads.expIntegralEi]

/-- RUBI 8.9 #32 -/
def rubi08_09Rule032XPowerOverLinearInProductLogClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule032XPowerOverLinearInProductLogClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:32"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .mul (.var "m") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.var "m"))) (.int (-1))))
  independent := ["m", "d", "a"]
  conditions := [.nint (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))]
  priority := 208073
  description := "RUBI 8.9 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:32" "8 Special functions/8.9 Product logarithm function.m#32"

/-- The heads `rubi08_09Rule032XPowerOverLinearInProductLogClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule032XPowerOverLinearInProductLogClosedForm.heads : List HeadSemantics := [OSR.Heads.productLog, OSR.Heads.incompleteGamma]

/-- RUBI 8.9 #32 for `a (m + 1) < 0`. -/
def rubi08_09Rule032XPowerOverLinearInProductLogClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi08_09Rule032XPowerOverLinearInProductLogClosedFormNondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:32"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .mul (.var "m") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.var "m"))) (.int (-1))))
  independent := ["m", "d", "a"]
  conditions := [.nint (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .gt (.int 0) (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1)))]
  priority := 208073
  description := "RUBI 8.9 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:32" "8 Special functions/8.9 Product logarithm function.m#32"

/-- The heads `rubi08_09Rule032XPowerOverLinearInProductLogClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule032XPowerOverLinearInProductLogClosedFormNondegenerate.heads : List HeadSemantics := rubi08_09Rule032XPowerOverLinearInProductLogClosedForm.heads

/-- RUBI 8.9 #37 -/
def rubi08_09Rule037XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule037XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:37"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))]))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1))))
  independent := ["m", "a", "n", "p", "d"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))]
  priority := 208078
  description := "RUBI 8.9 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:37" "8 Special functions/8.9 Product logarithm function.m#37"

/-- The heads `rubi08_09Rule037XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule037XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.productLog, OSR.Heads.expIntegralEi]

/-- RUBI 8.9 #42 -/
def rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:42"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))]))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .mul (.var "m") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.app2 .add (.var "m") (.var "p")))) (.int (-1))))
  independent := ["m", "c", "a", "p", "d"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))]
  priority := 208083
  description := "RUBI 8.9 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:42" "8 Special functions/8.9 Product logarithm function.m#42"

/-- The heads `rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm.heads : List HeadSemantics := [OSR.Heads.productLog, OSR.Heads.incompleteGamma]

/-- RUBI 8.9 #42 for `a (m + 1) < 0` and `m` that is not an integer. -/
def rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormNondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:42"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))]))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .mul (.var "m") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.app2 .add (.var "m") (.var "p")))) (.int (-1))))
  independent := ["m", "c", "a", "p", "d"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.int 0) (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))),
    .nint (.var "m")]
  priority := 208083
  description := "RUBI 8.9 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:42" "8 Special functions/8.9 Product logarithm function.m#42"

/-- The heads `rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormNondegenerate.heads : List HeadSemantics := rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm.heads

end

end OSR.Rubi
