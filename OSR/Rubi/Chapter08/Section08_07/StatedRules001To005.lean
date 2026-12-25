module

public import OSR.Heads.PolyGamma
public import OSR.Heads.Zeta
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.7 Zeta function: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.7 #1 -/
def rubi08_07Rule001ZetaRewriting : CalculusRule where
  id := "integration.rubi08_07Rule001ZetaRewriting"; legacyId := some "rubi:8 Special functions/8.7 Zeta function:1"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "Zeta"⟩ (.args [(.int 2), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.var "I1")
  integrals := [("I1", (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.int 1), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 208011
  description := "RUBI 8.7 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.7 Zeta function:1" "8 Special functions/8.7 Zeta function.m#1"

/-- The heads `rubi08_07Rule001ZetaRewriting` uses, with their registered meanings. -/
noncomputable def rubi08_07Rule001ZetaRewriting.heads : List HeadSemantics := [OSR.Heads.polyGamma, Heads.hurwitzZeta]

/-- RUBI 8.7 #2 -/
def rubi08_07Rule002ZetaClosedForm : CalculusRule where
  id := "integration.rubi08_07Rule002ZetaClosedForm"; legacyId := some "rubi:8 Special functions/8.7 Zeta function:2"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "Zeta"⟩ (.args [(.var "s"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1))))
  independent := ["s", "a", "b"]
  conditions := [.ne (.var "s") (.int 1),
    .ne (.var "s") (.int 2),
    .ne (.var "b") (.int 0)]
  priority := 208012
  description := "RUBI 8.7 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.7 Zeta function:2" "8 Special functions/8.7 Zeta function.m#2"

/-- The heads `rubi08_07Rule002ZetaClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_07Rule002ZetaClosedForm.heads : List HeadSemantics := [Heads.hurwitzZeta]

/-- RUBI 8.7 #3 -/
def rubi08_07Rule003LinearPowerTimesZetaRewriting : CalculusRule where
  id := "integration.rubi08_07Rule003LinearPowerTimesZetaRewriting"; legacyId := some "rubi:8 Special functions/8.7 Zeta function:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.int 2), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "PolyGamma"⟩ (.args [(.int 1), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.rat (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208013
  description := "RUBI 8.7 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.7 Zeta function:3" "8 Special functions/8.7 Zeta function.m#3"

/-- The heads `rubi08_07Rule003LinearPowerTimesZetaRewriting` uses, with their registered meanings. -/
noncomputable def rubi08_07Rule003LinearPowerTimesZetaRewriting.heads : List HeadSemantics := [OSR.Heads.polyGamma, Heads.hurwitzZeta]

/-- RUBI 8.7 #4 -/
def rubi08_07Rule004LinearPowerTimesZetaReduction : CalculusRule where
  id := "integration.rubi08_07Rule004LinearPowerTimesZetaReduction"; legacyId := some "rubi:8 Special functions/8.7 Zeta function:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.var "s"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "s", "a", "b"]
  conditions := [.ne (.var "s") (.int 1),
    .ne (.var "s") (.int 2),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208014
  description := "RUBI 8.7 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.7 Zeta function:4" "8 Special functions/8.7 Zeta function.m#4"

/-- The heads `rubi08_07Rule004LinearPowerTimesZetaReduction` uses, with their registered meanings. -/
noncomputable def rubi08_07Rule004LinearPowerTimesZetaReduction.heads : List HeadSemantics := [Heads.hurwitzZeta]

/-- RUBI 8.7 #5 -/
def rubi08_07Rule005LinearPowerTimesZetaReduction : CalculusRule where
  id := "integration.rubi08_07Rule005LinearPowerTimesZetaReduction"; legacyId := some "rubi:8 Special functions/8.7 Zeta function:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.var "s"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.var "s"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "s")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.app2 .add (.var "s") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "s", "a", "b"]
  conditions := [.ne (.var "s") (.int 1),
    .ne (.var "s") (.int 2),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208015
  description := "RUBI 8.7 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.7 Zeta function:5" "8 Special functions/8.7 Zeta function.m#5"

/-- The heads `rubi08_07Rule005LinearPowerTimesZetaReduction` uses, with their registered meanings. -/
noncomputable def rubi08_07Rule005LinearPowerTimesZetaReduction.heads : List HeadSemantics := [Heads.hurwitzZeta]

/-- RUBI 8.7 #5 with the added condition `s ≠ 0` -/
def rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate : CalculusRule where
  id := "integration.rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate"; legacyId := some "rubi:8 Special functions/8.7 Zeta function:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.var "s"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.var "s"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "s")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Zeta"⟩ (.args [(.app2 .add (.var "s") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "s", "a", "b"]
  conditions := [.ne (.var "s") (.int 1),
    .ne (.var "s") (.int 2),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "s") (.int 0)]
  priority := 208015
  description := "RUBI 8.7 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.7 Zeta function:5" "8 Special functions/8.7 Zeta function.m#5"

/-- The heads `rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_07Rule005LinearPowerTimesZetaReductionNondegenerate.heads : List HeadSemantics := rubi08_07Rule005LinearPowerTimesZetaReduction.heads

end

end OSR.Rubi
