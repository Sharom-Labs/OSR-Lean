module

public import OSR.Heads.Erf
public import OSR.Heads.FresnelC
public import OSR.Heads.FresnelS
public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.2 Fresnel integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.2 #1 -/
def rubi08_02Rule001FresnelSClosedForm : CalculusRule where
  id := "integration.rubi08_02Rule001FresnelSClosedForm"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:1"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app1 .cos (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))) (.pow (.app2 .mul (.var "b") (.const .pi)) (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207848
  description := "RUBI 8.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:1" "8 Special functions/8.2 Fresnel integral functions.m#1"

/-- The heads `rubi08_02Rule001FresnelSClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule001FresnelSClosedForm.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #2 -/
def rubi08_02Rule002FresnelCClosedForm : CalculusRule where
  id := "integration.rubi08_02Rule002FresnelCClosedForm"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:2"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))))) (.pow (.app2 .mul (.var "b") (.const .pi)) (.int (-1)))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207849
  description := "RUBI 8.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:2" "8 Special functions/8.2 Fresnel integral functions.m#2"

/-- The heads `rubi08_02Rule002FresnelCClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule002FresnelCClosedForm.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #3 -/
def rubi08_02Rule003FresnelSSquaredReduction : CalculusRule where
  id := "integration.rubi08_02Rule003FresnelSSquaredReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app1 .sin (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207850
  description := "RUBI 8.2 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:3" "8 Special functions/8.2 Fresnel integral functions.m#3"

/-- The heads `rubi08_02Rule003FresnelSSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule003FresnelSSquaredReduction.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #4 -/
def rubi08_02Rule004FresnelCSquaredReduction : CalculusRule where
  id := "integration.rubi08_02Rule004FresnelCSquaredReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app1 .cos (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207851
  description := "RUBI 8.2 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:4" "8 Special functions/8.2 Fresnel integral functions.m#4"

/-- The heads `rubi08_02Rule004FresnelCSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule004FresnelCSquaredReduction.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #5 -/
def rubi08_02Rule005FresnelSPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_02Rule005FresnelSPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207852
  description := "RUBI 8.2 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:5" "8 Special functions/8.2 Fresnel integral functions.m#5"

/-- The heads `rubi08_02Rule005FresnelSPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule005FresnelSPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #6 -/
def rubi08_02Rule006FresnelCPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_02Rule006FresnelCPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207853
  description := "RUBI 8.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:6" "8 Special functions/8.2 Fresnel integral functions.m#6"

/-- The heads `rubi08_02Rule006FresnelCPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule006FresnelCPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #7 -/
def rubi08_02Rule007FresnelSOverXExpansion : CalculusRule where
  id := "integration.rubi08_02Rule007FresnelSOverXExpansion"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 4) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args [])))) (.pow (.int 4) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args [])))) (.var "b")) (.var "x"))])) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "b")) (.var "x"))])) (.pow (.var "x") (.int (-1)))))]
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207854
  description := "RUBI 8.2 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:7" "8 Special functions/8.2 Fresnel integral functions.m#7"

/-- The heads `rubi08_02Rule007FresnelSOverXExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule007FresnelSOverXExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erf, OSR.Heads.fresnelS]

/-- RUBI 8.2 #8 -/
def rubi08_02Rule008FresnelCOverXExpansion : CalculusRule where
  id := "integration.rubi08_02Rule008FresnelCOverXExpansion"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args [])))) (.pow (.int 4) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 4) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args [])))) (.var "b")) (.var "x"))])) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "b")) (.var "x"))])) (.pow (.var "x") (.int (-1)))))]
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207855
  description := "RUBI 8.2 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:8" "8 Special functions/8.2 Fresnel integral functions.m#8"

/-- The heads `rubi08_02Rule008FresnelCOverXExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule008FresnelCOverXExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erf, OSR.Heads.fresnelC]

/-- RUBI 8.2 #9 -/
def rubi08_02Rule009XPowerTimesFresnelSReduction : CalculusRule where
  id := "integration.rubi08_02Rule009XPowerTimesFresnelSReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))))]
  independent := ["d", "m", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207856
  description := "RUBI 8.2 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:9" "8 Special functions/8.2 Fresnel integral functions.m#9"

/-- The heads `rubi08_02Rule009XPowerTimesFresnelSReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule009XPowerTimesFresnelSReduction.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #10 -/
def rubi08_02Rule010XPowerTimesFresnelCReduction : CalculusRule where
  id := "integration.rubi08_02Rule010XPowerTimesFresnelCReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))))]
  independent := ["d", "m", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207857
  description := "RUBI 8.2 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:10" "8 Special functions/8.2 Fresnel integral functions.m#10"

/-- The heads `rubi08_02Rule010XPowerTimesFresnelCReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule010XPowerTimesFresnelCReduction.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #11 -/
def rubi08_02Rule011LinearPowerTimesFresnelSReduction : CalculusRule where
  id := "integration.rubi08_02Rule011LinearPowerTimesFresnelSReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207858
  description := "RUBI 8.2 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:11" "8 Special functions/8.2 Fresnel integral functions.m#11"

/-- The heads `rubi08_02Rule011LinearPowerTimesFresnelSReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule011LinearPowerTimesFresnelSReduction.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #12 -/
def rubi08_02Rule012LinearPowerTimesFresnelCReduction : CalculusRule where
  id := "integration.rubi08_02Rule012LinearPowerTimesFresnelCReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207859
  description := "RUBI 8.2 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:12" "8 Special functions/8.2 Fresnel integral functions.m#12"

/-- The heads `rubi08_02Rule012LinearPowerTimesFresnelCReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule012LinearPowerTimesFresnelCReduction.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #13 -/
def rubi08_02Rule013XPowerTimesFresnelSSquaredReduction : CalculusRule where
  id := "integration.rubi08_02Rule013XPowerTimesFresnelSSquaredReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207860
  description := "RUBI 8.2 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:13" "8 Special functions/8.2 Fresnel integral functions.m#13"

/-- The heads `rubi08_02Rule013XPowerTimesFresnelSSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule013XPowerTimesFresnelSSquaredReduction.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #14 -/
def rubi08_02Rule014XPowerTimesFresnelCSquaredReduction : CalculusRule where
  id := "integration.rubi08_02Rule014XPowerTimesFresnelCSquaredReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "b"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207861
  description := "RUBI 8.2 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:14" "8 Special functions/8.2 Fresnel integral functions.m#14"

/-- The heads `rubi08_02Rule014XPowerTimesFresnelCSquaredReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule014XPowerTimesFresnelCSquaredReduction.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #15 -/
def rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution : CalculusRule where
  id := "integration.rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.var "x")])) (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.var "d") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207862
  description := "RUBI 8.2 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:15" "8 Special functions/8.2 Fresnel integral functions.m#15"

/-- The heads `rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule015LinearPowerTimesFresnelSSquaredSubstitution.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #16 -/
def rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution : CalculusRule where
  id := "integration.rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.var "x")])) (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.var "d") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207863
  description := "RUBI 8.2 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:16" "8 Special functions/8.2 Fresnel integral functions.m#16"

/-- The heads `rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule016LinearPowerTimesFresnelCSquaredSubstitution.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #17 -/
def rubi08_02Rule017LinearPowerTimesFresnelSPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_02Rule017LinearPowerTimesFresnelSPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207864
  description := "RUBI 8.2 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:17" "8 Special functions/8.2 Fresnel integral functions.m#17"

/-- The heads `rubi08_02Rule017LinearPowerTimesFresnelSPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule017LinearPowerTimesFresnelSPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #18 -/
def rubi08_02Rule018LinearPowerTimesFresnelCPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_02Rule018LinearPowerTimesFresnelCPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207865
  description := "RUBI 8.2 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:18" "8 Special functions/8.2 Fresnel integral functions.m#18"

/-- The heads `rubi08_02Rule018LinearPowerTimesFresnelCPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule018LinearPowerTimesFresnelCPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #19 -/
def rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion : CalculusRule where
  id := "integration.rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 4) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args [])))) (.pow (.int 4) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args [])))) (.var "b")) (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "b")) (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.const .pi) (.int 2))) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207866
  description := "RUBI 8.2 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:19" "8 Special functions/8.2 Fresnel integral functions.m#19"

/-- The heads `rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erf, OSR.Heads.fresnelS]

/-- RUBI 8.2 #20 -/
def rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion : CalculusRule where
  id := "integration.rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args [])))) (.pow (.int 4) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 4) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args [])))) (.var "b")) (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))))) (.var "b")) (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.const .pi) (.int 2))) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207867
  description := "RUBI 8.2 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:20" "8 Special functions/8.2 Fresnel integral functions.m#20"

/-- The heads `rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erf, OSR.Heads.fresnelC]

/-- RUBI 8.2 #21 -/
def rubi08_02Rule021ExpOfQuadraticBinomialTimesFresnelSPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_02Rule021ExpOfQuadraticBinomialTimesFresnelSPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207868
  description := "RUBI 8.2 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:21" "8 Special functions/8.2 Fresnel integral functions.m#21"

/-- The heads `rubi08_02Rule021ExpOfQuadraticBinomialTimesFresnelSPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule021ExpOfQuadraticBinomialTimesFresnelSPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #22 -/
def rubi08_02Rule022ExpOfQuadraticBinomialTimesFresnelCPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_02Rule022ExpOfQuadraticBinomialTimesFresnelCPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207869
  description := "RUBI 8.2 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:22" "8 Special functions/8.2 Fresnel integral functions.m#22"

/-- The heads `rubi08_02Rule022ExpOfQuadraticBinomialTimesFresnelCPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule022ExpOfQuadraticBinomialTimesFresnelCPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #23 -/
def rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution : CalculusRule where
  id := "integration.rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.var "b")) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["d", "b", "n"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207870
  description := "RUBI 8.2 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:23" "8 Special functions/8.2 Fresnel integral functions.m#23"

/-- The heads `rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule023SinOfXSquaredTimesFresnelSPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #24 -/
def rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution : CalculusRule where
  id := "integration.rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.var "b")) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["d", "b", "n"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207871
  description := "RUBI 8.2 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:24" "8 Special functions/8.2 Fresnel integral functions.m#24"

/-- The heads `rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #24 for `d = π b^2/2`. -/
def rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.var "b")) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["d", "b", "n"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .eq (.var "d") (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.var "b") (.int 2)))]
  priority := 207871
  description := "RUBI 8.2 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:24" "8 Special functions/8.2 Fresnel integral functions.m#24"

/-- The heads `rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitutionNondegenerate.heads : List HeadSemantics := rubi08_02Rule024CosOfXSquaredTimesFresnelCPowerSubstitution.heads

/-- RUBI 8.2 #25 -/
def rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion : CalculusRule where
  id := "integration.rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app1 .sin (.var "c")) (.var "I1")) (.app2 .mul (.app1 .cos (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207872
  description := "RUBI 8.2 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:25" "8 Special functions/8.2 Fresnel integral functions.m#25"

/-- The heads `rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule025SinOfQuadraticBinomialTimesFresnelSExpansion.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #26 -/
def rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion : CalculusRule where
  id := "integration.rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.var "c")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.var "c"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207873
  description := "RUBI 8.2 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:26" "8 Special functions/8.2 Fresnel integral functions.m#26"

/-- The heads `rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule026CosOfQuadraticBinomialTimesFresnelCExpansion.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #27 -/
def rubi08_02Rule027SinOfQuadraticBinomialTimesFresnelSPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_02Rule027SinOfQuadraticBinomialTimesFresnelSPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207874
  description := "RUBI 8.2 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:27" "8 Special functions/8.2 Fresnel integral functions.m#27"

/-- The heads `rubi08_02Rule027SinOfQuadraticBinomialTimesFresnelSPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule027SinOfQuadraticBinomialTimesFresnelSPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #28 -/
def rubi08_02Rule028CosOfQuadraticBinomialTimesFresnelCPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_02Rule028CosOfQuadraticBinomialTimesFresnelCPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207875
  description := "RUBI 8.2 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:28" "8 Special functions/8.2 Fresnel integral functions.m#28"

/-- The heads `rubi08_02Rule028CosOfQuadraticBinomialTimesFresnelCPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule028CosOfQuadraticBinomialTimesFresnelCPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #31 -/
def rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion : CalculusRule where
  id := "integration.rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.var "c")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.var "c"))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207878
  description := "RUBI 8.2 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:31" "8 Special functions/8.2 Fresnel integral functions.m#31"

/-- The heads `rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule031CosOfQuadraticBinomialTimesFresnelSExpansion.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #32 -/
def rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion : CalculusRule where
  id := "integration.rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app1 .sin (.var "c")) (.var "I1")) (.app2 .mul (.app1 .cos (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207879
  description := "RUBI 8.2 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:32" "8 Special functions/8.2 Fresnel integral functions.m#32"

/-- The heads `rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule032SinOfQuadraticBinomialTimesFresnelCExpansion.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #33 -/
def rubi08_02Rule033CosOfQuadraticBinomialTimesFresnelSPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_02Rule033CosOfQuadraticBinomialTimesFresnelSPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207880
  description := "RUBI 8.2 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:33" "8 Special functions/8.2 Fresnel integral functions.m#33"

/-- The heads `rubi08_02Rule033CosOfQuadraticBinomialTimesFresnelSPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule033CosOfQuadraticBinomialTimesFresnelSPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #34 -/
def rubi08_02Rule034SinOfQuadraticBinomialTimesFresnelCPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_02Rule034SinOfQuadraticBinomialTimesFresnelCPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207881
  description := "RUBI 8.2 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:34" "8 Special functions/8.2 Fresnel integral functions.m#34"

/-- The heads `rubi08_02Rule034SinOfQuadraticBinomialTimesFresnelCPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule034SinOfQuadraticBinomialTimesFresnelCPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #35 -/
def rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction : CalculusRule where
  id := "integration.rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.const .pi)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))]
  independent := ["d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207882
  description := "RUBI 8.2 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:35" "8 Special functions/8.2 Fresnel integral functions.m#35"

/-- The heads `rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule035XTimesSinOfXSquaredTimesFresnelSReduction.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #36 -/
def rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction : CalculusRule where
  id := "integration.rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.int 4) (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))]
  independent := ["d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207883
  description := "RUBI 8.2 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:36" "8 Special functions/8.2 Fresnel integral functions.m#36"

/-- The heads `rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule036XTimesCosOfXSquaredTimesFresnelCReduction.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #37 -/
def rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction : CalculusRule where
  id := "integration.rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.const .pi)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207884
  description := "RUBI 8.2 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:37" "8 Special functions/8.2 Fresnel integral functions.m#37"

/-- The heads `rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule037XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #38 -/
def rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction : CalculusRule where
  id := "integration.rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.int 4) (.var "d")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207885
  description := "RUBI 8.2 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:38" "8 Special functions/8.2 Fresnel integral functions.m#38"

/-- The heads `rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule038XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #39 -/
def rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction : CalculusRule where
  id := "integration.rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.const .pi) (.var "b")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.app2 .mul (.const .pi) (.var "b")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.int (-2)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207886
  description := "RUBI 8.2 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:39" "8 Special functions/8.2 Fresnel integral functions.m#39"

/-- The heads `rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule039XPowerTimesSinOfXSquaredTimesFresnelSReduction.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #40 -/
def rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction : CalculusRule where
  id := "integration.rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.int (-2)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207887
  description := "RUBI 8.2 #40"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:40" "8 Special functions/8.2 Fresnel integral functions.m#40"

/-- The heads `rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule040XPowerTimesCosOfXSquaredTimesFresnelCReduction.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #41 -/
def rubi08_02Rule041XPowerTimesSinOfQuadraticBinomialTimesFresnelSPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_02Rule041XPowerTimesSinOfQuadraticBinomialTimesFresnelSPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207888
  description := "RUBI 8.2 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:41" "8 Special functions/8.2 Fresnel integral functions.m#41"

/-- The heads `rubi08_02Rule041XPowerTimesSinOfQuadraticBinomialTimesFresnelSPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule041XPowerTimesSinOfQuadraticBinomialTimesFresnelSPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #42 -/
def rubi08_02Rule042XPowerTimesCosOfQuadraticBinomialTimesFresnelCPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_02Rule042XPowerTimesCosOfQuadraticBinomialTimesFresnelCPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207889
  description := "RUBI 8.2 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:42" "8 Special functions/8.2 Fresnel integral functions.m#42"

/-- The heads `rubi08_02Rule042XPowerTimesCosOfQuadraticBinomialTimesFresnelCPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule042XPowerTimesCosOfQuadraticBinomialTimesFresnelCPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #43 -/
def rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction : CalculusRule where
  id := "integration.rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))]
  independent := ["d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207890
  description := "RUBI 8.2 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:43" "8 Special functions/8.2 Fresnel integral functions.m#43"

/-- The heads `rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule043XTimesCosOfXSquaredTimesFresnelSReduction.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #44 -/
def rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction : CalculusRule where
  id := "integration.rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))]
  independent := ["d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207891
  description := "RUBI 8.2 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:44" "8 Special functions/8.2 Fresnel integral functions.m#44"

/-- The heads `rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule044XTimesSinOfXSquaredTimesFresnelCReduction.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #45 -/
def rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction : CalculusRule where
  id := "integration.rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207892
  description := "RUBI 8.2 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:45" "8 Special functions/8.2 Fresnel integral functions.m#45"

/-- The heads `rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule045XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #46 -/
def rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction : CalculusRule where
  id := "integration.rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207893
  description := "RUBI 8.2 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:46" "8 Special functions/8.2 Fresnel integral functions.m#46"

/-- The heads `rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule046XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #47 -/
def rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction : CalculusRule where
  id := "integration.rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.app2 .mul (.const .pi) (.var "b")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207894
  description := "RUBI 8.2 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:47" "8 Special functions/8.2 Fresnel integral functions.m#47"

/-- The heads `rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule047XPowerTimesCosOfXSquaredTimesFresnelSReduction.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #48 -/
def rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction : CalculusRule where
  id := "integration.rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["m", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207895
  description := "RUBI 8.2 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:48" "8 Special functions/8.2 Fresnel integral functions.m#48"

/-- The heads `rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule048XPowerTimesSinOfXSquaredTimesFresnelCReduction.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #49 -/
def rubi08_02Rule049XPowerTimesCosOfQuadraticBinomialTimesFresnelSPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_02Rule049XPowerTimesCosOfQuadraticBinomialTimesFresnelSPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207896
  description := "RUBI 8.2 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:49" "8 Special functions/8.2 Fresnel integral functions.m#49"

/-- The heads `rubi08_02Rule049XPowerTimesCosOfQuadraticBinomialTimesFresnelSPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule049XPowerTimesCosOfQuadraticBinomialTimesFresnelSPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #50 -/
def rubi08_02Rule050XPowerTimesSinOfQuadraticBinomialTimesFresnelCPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_02Rule050XPowerTimesSinOfQuadraticBinomialTimesFresnelCPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207897
  description := "RUBI 8.2 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:50" "8 Special functions/8.2 Fresnel integral functions.m#50"

/-- The heads `rubi08_02Rule050XPowerTimesSinOfQuadraticBinomialTimesFresnelCPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule050XPowerTimesSinOfQuadraticBinomialTimesFresnelCPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #51 -/
def rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:51"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app1 .sin (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207898
  description := "RUBI 8.2 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:51" "8 Special functions/8.2 Fresnel integral functions.m#51"

/-- The heads `rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule051FresnelSOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #52 -/
def rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:52"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "I1")))
  integrals := [("I1", (.app1 .cos (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2)))))]
  independent := ["d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207899
  description := "RUBI 8.2 #52"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:52" "8 Special functions/8.2 Fresnel integral functions.m#52"

/-- The heads `rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule052FresnelCOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.fresnelC]

/-- RUBI 8.2 #54 -/
def rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2))))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207901
  description := "RUBI 8.2 #54"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:54" "8 Special functions/8.2 Fresnel integral functions.m#54"

/-- The heads `rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule054XPowerTimesFresnelSOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.fresnelS]

/-- RUBI 8.2 #55 -/
def rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .mul (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.int 2))))))]
  independent := ["e", "m", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 207902
  description := "RUBI 8.2 #55"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.2 Fresnel integral functions:55" "8 Special functions/8.2 Fresnel integral functions.m#55"

/-- The heads `rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_02Rule055XPowerTimesFresnelCOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.fresnelC]

end

end OSR.Rubi
