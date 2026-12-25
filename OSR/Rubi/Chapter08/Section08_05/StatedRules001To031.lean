module

public import OSR.Heads.CoshIntegral
public import OSR.Heads.SinhIntegral
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.5 Hyperbolic integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.5 #1 -/
def rubi08_05Rule001SinhIntegralClosedForm : CalculusRule where
  id := "integration.rubi08_05Rule001SinhIntegralClosedForm"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:1"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "b") (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207958
  description := "RUBI 8.5 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:1" "8 Special functions/8.5 Hyperbolic integral functions.m#1"

/-- The heads `rubi08_05Rule001SinhIntegralClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule001SinhIntegralClosedForm.heads : List HeadSemantics := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #2 -/
def rubi08_05Rule002CoshIntegralClosedForm : CalculusRule where
  id := "integration.rubi08_05Rule002CoshIntegralClosedForm"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:2"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "b") (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207959
  description := "RUBI 8.5 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:2" "8 Special functions/8.5 Hyperbolic integral functions.m#2"

/-- The heads `rubi08_05Rule002CoshIntegralClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule002CoshIntegralClosedForm.heads : List HeadSemantics := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #5 -/
def rubi08_05Rule005LinearPowerTimesSinhIntegralReduction : CalculusRule where
  id := "integration.rubi08_05Rule005LinearPowerTimesSinhIntegralReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 207962
  description := "RUBI 8.5 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:5" "8 Special functions/8.5 Hyperbolic integral functions.m#5"

/-- The heads `rubi08_05Rule005LinearPowerTimesSinhIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule005LinearPowerTimesSinhIntegralReduction.heads : List HeadSemantics := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #6 -/
def rubi08_05Rule006LinearPowerTimesCoshIntegralReduction : CalculusRule where
  id := "integration.rubi08_05Rule006LinearPowerTimesCoshIntegralReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207963
  description := "RUBI 8.5 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:6" "8 Special functions/8.5 Hyperbolic integral functions.m#6"

/-- The heads `rubi08_05Rule006LinearPowerTimesCoshIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule006LinearPowerTimesCoshIntegralReduction.heads : List HeadSemantics := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #7 -/
def rubi08_05Rule007SinhIntegralSquaredReduction : CalculusRule where
  id := "integration.rubi08_05Rule007SinhIntegralSquaredReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207964
  description := "RUBI 8.5 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:7" "8 Special functions/8.5 Hyperbolic integral functions.m#7"

/-- The heads `rubi08_05Rule007SinhIntegralSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule007SinhIntegralSquaredReduction.heads : List HeadSemantics := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #8 -/
def rubi08_05Rule008CoshIntegralSquaredReduction : CalculusRule where
  id := "integration.rubi08_05Rule008CoshIntegralSquaredReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207965
  description := "RUBI 8.5 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:8" "8 Special functions/8.5 Hyperbolic integral functions.m#8"

/-- The heads `rubi08_05Rule008CoshIntegralSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule008CoshIntegralSquaredReduction.heads : List HeadSemantics := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #9 -/
def rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction : CalculusRule where
  id := "integration.rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sinh (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207966
  description := "RUBI 8.5 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:9" "8 Special functions/8.5 Hyperbolic integral functions.m#9"

/-- The heads `rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule009XPowerTimesSinhIntegralSquaredReduction.heads : List HeadSemantics := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #10 -/
def rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction : CalculusRule where
  id := "integration.rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cosh (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207967
  description := "RUBI 8.5 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:10" "8 Special functions/8.5 Hyperbolic integral functions.m#10"

/-- The heads `rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule010XPowerTimesCoshIntegralSquaredReduction.heads : List HeadSemantics := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #11 -/
def rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction : CalculusRule where
  id := "integration.rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207968
  description := "RUBI 8.5 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:11" "8 Special functions/8.5 Hyperbolic integral functions.m#11"

/-- The heads `rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule011LinearPowerTimesSinhIntegralSquaredReduction.heads : List HeadSemantics := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #12 -/
def rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction : CalculusRule where
  id := "integration.rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207969
  description := "RUBI 8.5 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:12" "8 Special functions/8.5 Hyperbolic integral functions.m#12"

/-- The heads `rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule012LinearPowerTimesCoshIntegralSquaredReduction.heads : List HeadSemantics := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #13 -/
def rubi08_05Rule015SinhTimesSinhIntegralReduction : CalculusRule where
  id := "integration.rubi08_05Rule015SinhTimesSinhIntegralReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207970
  description := "RUBI 8.5 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:13" "8 Special functions/8.5 Hyperbolic integral functions.m#13"

/-- The heads `rubi08_05Rule015SinhTimesSinhIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule015SinhTimesSinhIntegralReduction.heads : List HeadSemantics := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #14 -/
def rubi08_05Rule016CoshTimesCoshIntegralReduction : CalculusRule where
  id := "integration.rubi08_05Rule016CoshTimesCoshIntegralReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207971
  description := "RUBI 8.5 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:14" "8 Special functions/8.5 Hyperbolic integral functions.m#14"

/-- The heads `rubi08_05Rule016CoshTimesCoshIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule016CoshTimesCoshIntegralReduction.heads : List HeadSemantics := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #15 -/
def rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction : CalculusRule where
  id := "integration.rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207972
  description := "RUBI 8.5 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:15" "8 Special functions/8.5 Hyperbolic integral functions.m#15"

/-- The heads `rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule017LinearPowerTimesSinhTimesSinhIntegralReduction.heads : List HeadSemantics := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #16 -/
def rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction : CalculusRule where
  id := "integration.rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207973
  description := "RUBI 8.5 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:16" "8 Special functions/8.5 Hyperbolic integral functions.m#16"

/-- The heads `rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule018LinearPowerTimesCoshTimesCoshIntegralReduction.heads : List HeadSemantics := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #17 -/
def rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction : CalculusRule where
  id := "integration.rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207974
  description := "RUBI 8.5 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:17" "8 Special functions/8.5 Hyperbolic integral functions.m#17"

/-- The heads `rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule019LinearPowerTimesSinhTimesSinhIntegralReduction.heads : List HeadSemantics := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #18 -/
def rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction : CalculusRule where
  id := "integration.rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207975
  description := "RUBI 8.5 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:18" "8 Special functions/8.5 Hyperbolic integral functions.m#18"

/-- The heads `rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule020LinearPowerTimesCoshTimesCoshIntegralReduction.heads : List HeadSemantics := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #19 -/
def rubi08_05Rule021CoshTimesSinhIntegralReduction : CalculusRule where
  id := "integration.rubi08_05Rule021CoshTimesSinhIntegralReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207976
  description := "RUBI 8.5 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:19" "8 Special functions/8.5 Hyperbolic integral functions.m#19"

/-- The heads `rubi08_05Rule021CoshTimesSinhIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule021CoshTimesSinhIntegralReduction.heads : List HeadSemantics := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #20 -/
def rubi08_05Rule022SinhTimesCoshIntegralReduction : CalculusRule where
  id := "integration.rubi08_05Rule022SinhTimesCoshIntegralReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207977
  description := "RUBI 8.5 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:20" "8 Special functions/8.5 Hyperbolic integral functions.m#20"

/-- The heads `rubi08_05Rule022SinhTimesCoshIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule022SinhTimesCoshIntegralReduction.heads : List HeadSemantics := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #21 -/
def rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction : CalculusRule where
  id := "integration.rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207978
  description := "RUBI 8.5 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:21" "8 Special functions/8.5 Hyperbolic integral functions.m#21"

/-- The heads `rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule023LinearPowerTimesCoshTimesSinhIntegralReduction.heads : List HeadSemantics := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #22 -/
def rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction : CalculusRule where
  id := "integration.rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207979
  description := "RUBI 8.5 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:22" "8 Special functions/8.5 Hyperbolic integral functions.m#22"

/-- The heads `rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule024LinearPowerTimesSinhTimesCoshIntegralReduction.heads : List HeadSemantics := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #23 -/
def rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction : CalculusRule where
  id := "integration.rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207980
  description := "RUBI 8.5 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:23" "8 Special functions/8.5 Hyperbolic integral functions.m#23"

/-- The heads `rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule025LinearPowerTimesCoshTimesSinhIntegralReduction.heads : List HeadSemantics := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #24 -/
def rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction : CalculusRule where
  id := "integration.rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207981
  description := "RUBI 8.5 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:24" "8 Special functions/8.5 Hyperbolic integral functions.m#24"

/-- The heads `rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule026LinearPowerTimesSinhTimesCoshIntegralReduction.heads : List HeadSemantics := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #25 -/
def rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:25"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int (-1)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207982
  description := "RUBI 8.5 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:25" "8 Special functions/8.5 Hyperbolic integral functions.m#25"

/-- The heads `rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule027SinhIntegralOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #26 -/
def rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:26"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int (-1)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207983
  description := "RUBI 8.5 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:26" "8 Special functions/8.5 Hyperbolic integral functions.m#26"

/-- The heads `rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule028CoshIntegralOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.coshIntegral]

/-- RUBI 8.5 #28 -/
def rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207985
  description := "RUBI 8.5 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:28" "8 Special functions/8.5 Hyperbolic integral functions.m#28"

/-- The heads `rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule030XPowerTimesSinhIntegralOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.sinhIntegral]

/-- RUBI 8.5 #29 -/
def rubi08_05Rule031XPowerTimesCoshIntegralOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_05Rule031XPowerTimesCoshIntegralOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.5 Hyperbolic integral functions:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207986
  description := "RUBI 8.5 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.5 Hyperbolic integral functions:29" "8 Special functions/8.5 Hyperbolic integral functions.m#29"

/-- The heads `rubi08_05Rule031XPowerTimesCoshIntegralOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_05Rule031XPowerTimesCoshIntegralOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.coshIntegral]

end

end OSR.Rubi
