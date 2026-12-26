module

public import OSR.Heads.Erf
public import OSR.Heads.FresnelC
public import OSR.Heads.FresnelS
public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.ExpressionAbbreviations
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

end

end OSR.Rubi
