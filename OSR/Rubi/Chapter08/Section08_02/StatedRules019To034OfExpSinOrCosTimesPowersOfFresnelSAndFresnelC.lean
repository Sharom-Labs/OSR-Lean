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

end

end OSR.Rubi
