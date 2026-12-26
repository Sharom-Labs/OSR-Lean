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

end

end OSR.Rubi
