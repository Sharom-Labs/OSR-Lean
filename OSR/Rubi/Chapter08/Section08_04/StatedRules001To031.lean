module

public import OSR.Heads.CosIntegral
public import OSR.Heads.SinIntegral
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.4 Trig integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.4 #1 -/
def rubi08_04Rule001SinIntegralClosedForm : CalculusRule where
  id := "integration.rubi08_04Rule001SinIntegralClosedForm"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:1"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.var "b") (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207929
  description := "RUBI 8.4 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:1" "8 Special functions/8.4 Trig integral functions.m#1"

/-- The heads `rubi08_04Rule001SinIntegralClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule001SinIntegralClosedForm.heads : List HeadSemantics := [OSR.Heads.sinIntegral]

/-- RUBI 8.4 #2 -/
def rubi08_04Rule002CosIntegralClosedForm : CalculusRule where
  id := "integration.rubi08_04Rule002CosIntegralClosedForm"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:2"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "b") (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207930
  description := "RUBI 8.4 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:2" "8 Special functions/8.4 Trig integral functions.m#2"

/-- The heads `rubi08_04Rule002CosIntegralClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule002CosIntegralClosedForm.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

/-- RUBI 8.4 #5 -/
def rubi08_04Rule005LinearPowerTimesSinIntegralReduction : CalculusRule where
  id := "integration.rubi08_04Rule005LinearPowerTimesSinIntegralReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 207933
  description := "RUBI 8.4 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:5" "8 Special functions/8.4 Trig integral functions.m#5"

/-- The heads `rubi08_04Rule005LinearPowerTimesSinIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule005LinearPowerTimesSinIntegralReduction.heads : List HeadSemantics := [OSR.Heads.sinIntegral]

/-- RUBI 8.4 #6 -/
def rubi08_04Rule006LinearPowerTimesCosIntegralReduction : CalculusRule where
  id := "integration.rubi08_04Rule006LinearPowerTimesCosIntegralReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207934
  description := "RUBI 8.4 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:6" "8 Special functions/8.4 Trig integral functions.m#6"

/-- The heads `rubi08_04Rule006LinearPowerTimesCosIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule006LinearPowerTimesCosIntegralReduction.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

/-- RUBI 8.4 #7 -/
def rubi08_04Rule007SinIntegralSquaredReduction : CalculusRule where
  id := "integration.rubi08_04Rule007SinIntegralSquaredReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207935
  description := "RUBI 8.4 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:7" "8 Special functions/8.4 Trig integral functions.m#7"

/-- The heads `rubi08_04Rule007SinIntegralSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule007SinIntegralSquaredReduction.heads : List HeadSemantics := [OSR.Heads.sinIntegral]

/-- RUBI 8.4 #8 -/
def rubi08_04Rule008CosIntegralSquaredReduction : CalculusRule where
  id := "integration.rubi08_04Rule008CosIntegralSquaredReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207936
  description := "RUBI 8.4 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:8" "8 Special functions/8.4 Trig integral functions.m#8"

/-- The heads `rubi08_04Rule008CosIntegralSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule008CosIntegralSquaredReduction.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

/-- RUBI 8.4 #9 -/
def rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction : CalculusRule where
  id := "integration.rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207937
  description := "RUBI 8.4 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:9" "8 Special functions/8.4 Trig integral functions.m#9"

/-- The heads `rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule009XPowerTimesSinIntegralSquaredReduction.heads : List HeadSemantics := [OSR.Heads.sinIntegral]

/-- RUBI 8.4 #10 -/
def rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction : CalculusRule where
  id := "integration.rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207938
  description := "RUBI 8.4 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:10" "8 Special functions/8.4 Trig integral functions.m#10"

/-- The heads `rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule010XPowerTimesCosIntegralSquaredReduction.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

/-- RUBI 8.4 #11 -/
def rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction : CalculusRule where
  id := "integration.rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207939
  description := "RUBI 8.4 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:11" "8 Special functions/8.4 Trig integral functions.m#11"

/-- The heads `rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule011LinearPowerTimesSinIntegralSquaredReduction.heads : List HeadSemantics := [OSR.Heads.sinIntegral]

/-- RUBI 8.4 #12 -/
def rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction : CalculusRule where
  id := "integration.rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207940
  description := "RUBI 8.4 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:12" "8 Special functions/8.4 Trig integral functions.m#12"

/-- The heads `rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule012LinearPowerTimesCosIntegralSquaredReduction.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

/-- RUBI 8.4 #13 -/
def rubi08_04Rule015SinTimesSinIntegralReduction : CalculusRule where
  id := "integration.rubi08_04Rule015SinTimesSinIntegralReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207941
  description := "RUBI 8.4 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:13" "8 Special functions/8.4 Trig integral functions.m#13"

/-- The heads `rubi08_04Rule015SinTimesSinIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule015SinTimesSinIntegralReduction.heads : List HeadSemantics := [OSR.Heads.sinIntegral]

/-- RUBI 8.4 #14 -/
def rubi08_04Rule016CosTimesCosIntegralReduction : CalculusRule where
  id := "integration.rubi08_04Rule016CosTimesCosIntegralReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207942
  description := "RUBI 8.4 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:14" "8 Special functions/8.4 Trig integral functions.m#14"

/-- The heads `rubi08_04Rule016CosTimesCosIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule016CosTimesCosIntegralReduction.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

/-- RUBI 8.4 #15 -/
def rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction : CalculusRule where
  id := "integration.rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207943
  description := "RUBI 8.4 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:15" "8 Special functions/8.4 Trig integral functions.m#15"

/-- The heads `rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule017LinearPowerTimesSinTimesSinIntegralReduction.heads : List HeadSemantics := [OSR.Heads.sinIntegral]

/-- RUBI 8.4 #16 -/
def rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction : CalculusRule where
  id := "integration.rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207944
  description := "RUBI 8.4 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:16" "8 Special functions/8.4 Trig integral functions.m#16"

/-- The heads `rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule018LinearPowerTimesCosTimesCosIntegralReduction.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

/-- RUBI 8.4 #17 -/
def rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction : CalculusRule where
  id := "integration.rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207945
  description := "RUBI 8.4 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:17" "8 Special functions/8.4 Trig integral functions.m#17"

/-- The heads `rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule019LinearPowerTimesSinTimesSinIntegralReduction.heads : List HeadSemantics := [OSR.Heads.sinIntegral]

/-- RUBI 8.4 #18 -/
def rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction : CalculusRule where
  id := "integration.rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207946
  description := "RUBI 8.4 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:18" "8 Special functions/8.4 Trig integral functions.m#18"

/-- The heads `rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule020LinearPowerTimesCosTimesCosIntegralReduction.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

/-- RUBI 8.4 #19 -/
def rubi08_04Rule021CosTimesSinIntegralReduction : CalculusRule where
  id := "integration.rubi08_04Rule021CosTimesSinIntegralReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207947
  description := "RUBI 8.4 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:19" "8 Special functions/8.4 Trig integral functions.m#19"

/-- The heads `rubi08_04Rule021CosTimesSinIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule021CosTimesSinIntegralReduction.heads : List HeadSemantics := [OSR.Heads.sinIntegral]

/-- RUBI 8.4 #20 -/
def rubi08_04Rule022SinTimesCosIntegralReduction : CalculusRule where
  id := "integration.rubi08_04Rule022SinTimesCosIntegralReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207948
  description := "RUBI 8.4 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:20" "8 Special functions/8.4 Trig integral functions.m#20"

/-- The heads `rubi08_04Rule022SinTimesCosIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule022SinTimesCosIntegralReduction.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

/-- RUBI 8.4 #21 -/
def rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction : CalculusRule where
  id := "integration.rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207949
  description := "RUBI 8.4 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:21" "8 Special functions/8.4 Trig integral functions.m#21"

/-- The heads `rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule023LinearPowerTimesCosTimesSinIntegralReduction.heads : List HeadSemantics := [OSR.Heads.sinIntegral]

/-- RUBI 8.4 #22 -/
def rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction : CalculusRule where
  id := "integration.rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207950
  description := "RUBI 8.4 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:22" "8 Special functions/8.4 Trig integral functions.m#22"

/-- The heads `rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule024LinearPowerTimesSinTimesCosIntegralReduction.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

/-- RUBI 8.4 #23 -/
def rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction : CalculusRule where
  id := "integration.rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 207951
  description := "RUBI 8.4 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:23" "8 Special functions/8.4 Trig integral functions.m#23"

/-- The heads `rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule025LinearPowerTimesCosTimesSinIntegralReduction.heads : List HeadSemantics := [OSR.Heads.sinIntegral]

/-- RUBI 8.4 #24 -/
def rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction : CalculusRule where
  id := "integration.rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))))]
  independent := ["e", "f", "m", "a", "b", "c", "d"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207952
  description := "RUBI 8.4 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:24" "8 Special functions/8.4 Trig integral functions.m#24"

/-- The heads `rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule026LinearPowerTimesSinTimesCosIntegralReduction.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

/-- RUBI 8.4 #25 -/
def rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:25"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int (-1)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207953
  description := "RUBI 8.4 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:25" "8 Special functions/8.4 Trig integral functions.m#25"

/-- The heads `rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule027SinIntegralOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.sinIntegral]

/-- RUBI 8.4 #26 -/
def rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:26"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int (-1)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207954
  description := "RUBI 8.4 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:26" "8 Special functions/8.4 Trig integral functions.m#26"

/-- The heads `rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule028CosIntegralOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

/-- RUBI 8.4 #28 -/
def rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int (-1)))))]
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
  priority := 207956
  description := "RUBI 8.4 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:28" "8 Special functions/8.4 Trig integral functions.m#28"

/-- The heads `rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule030XPowerTimesSinIntegralOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.sinIntegral]

/-- RUBI 8.4 #29 -/
def rubi08_04Rule031XPowerTimesCosIntegralOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_04Rule031XPowerTimesCosIntegralOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207957
  description := "RUBI 8.4 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.4 Trig integral functions:29" "8 Special functions/8.4 Trig integral functions.m#29"

/-- The heads `rubi08_04Rule031XPowerTimesCosIntegralOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_04Rule031XPowerTimesCosIntegralOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

end

end OSR.Rubi
