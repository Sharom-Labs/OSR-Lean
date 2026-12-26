module

public import OSR.Heads.FresnelC
public import OSR.Heads.FresnelS
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.2 Fresnel integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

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
