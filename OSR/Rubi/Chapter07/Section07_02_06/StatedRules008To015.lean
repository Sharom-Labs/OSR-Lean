module

public import OSR.Heads.CoshIntegral
public import OSR.Heads.SinhIntegral
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.2.6 Miscellaneous inverse hyperbolic cosine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.2.6 #8 -/
def rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 207245
  description := "RUBI 7.2.6 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:8" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#8"

/-- The heads `rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.sinhIntegral, OSR.Heads.coshIntegral]

/-- RUBI 7.2.6 #8 for `a/b ≥ 0`. -/
def rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0)]
  excluded := [(.var "x")]
  priority := 207245
  description := "RUBI 7.2.6 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:8" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#8"

/-- The heads `rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi07_02_06Rule008OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- RUBI 7.2.6 #9 -/
def rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207246
  description := "RUBI 7.2.6 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:9" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#9"

/-- The heads `rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.sinhIntegral, OSR.Heads.coshIntegral]

/-- RUBI 7.2.6 #9 for `a/b ≥ 0`. -/
def rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0)]
  priority := 207246
  description := "RUBI 7.2.6 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:9" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#9"

/-- The heads `rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi07_02_06Rule009OneOverLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- RUBI 7.2.6 #14 -/
def rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int 2) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 207251
  description := "RUBI 7.2.6 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:14" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#14"

/-- The heads `rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.sinhIntegral, OSR.Heads.coshIntegral]

/-- RUBI 7.2.6 #14 for `a/b ≥ 0`. -/
def rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int 2) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0)]
  excluded := [(.var "x")]
  priority := 207251
  description := "RUBI 7.2.6 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:14" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#14"

/-- The heads `rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi07_02_06Rule014OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- RUBI 7.2.6 #15 -/
def rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int (-2)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207252
  description := "RUBI 7.2.6 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:15" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#15"

/-- The heads `rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.sinhIntegral, OSR.Heads.coshIntegral]

/-- RUBI 7.2.6 #15 for `a/b ≥ 0`. -/
def rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int (-2)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0)]
  priority := 207252
  description := "RUBI 7.2.6 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:15" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#15"

/-- The heads `rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi07_02_06Rule015OneOverSquareOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

end

end OSR.Rubi
