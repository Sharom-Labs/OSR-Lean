module

public import OSR.Heads.Erfi
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.2.6 Miscellaneous inverse hyperbolic cosine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.2.6 #5 -/
def rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:5"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app1 .sinh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .sinh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .sinh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 207242
  description := "RUBI 7.2.6 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:5" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#5"

/-- The heads `rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.erfi]

/-- RUBI 7.2.6 #5 where the square root of `b` has a value and is not 0. -/
def rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:5"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app1 .sinh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .sinh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .sinh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  excluded := [(.var "x")]
  priority := 207242
  description := "RUBI 7.2.6 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:5" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#5"

/-- The heads `rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- RUBI 7.2.6 #6 -/
def rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:6"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app1 .cosh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .cosh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .cosh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207243
  description := "RUBI 7.2.6 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:6" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#6"

/-- The heads `rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.erfi]

/-- RUBI 7.2.6 #6 where the square root of `b` has a value and is not 0. -/
def rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:6"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app1 .cosh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .cosh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .cosh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  priority := 207243
  description := "RUBI 7.2.6 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:6" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#6"

/-- The heads `rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- RUBI 7.2.6 #10 -/
def rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:10"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 207247
  description := "RUBI 7.2.6 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:10" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#10"

/-- The heads `rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.erfi]

/-- RUBI 7.2.6 #10 where the square root of `b` has a value and is not 0. -/
def rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:10"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  excluded := [(.var "x")]
  priority := 207247
  description := "RUBI 7.2.6 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:10" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#10"

/-- The heads `rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- RUBI 7.2.6 #11 -/
def rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207248
  description := "RUBI 7.2.6 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:11" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#11"

/-- The heads `rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.erfi]

/-- RUBI 7.2.6 #11 where the square root of `b` has a value and is not 0. -/
def rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  priority := 207248
  description := "RUBI 7.2.6 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:11" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#11"

/-- The heads `rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- RUBI 7.2.6 #12 -/
def rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int 2) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 207249
  description := "RUBI 7.2.6 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:12" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#12"

/-- The heads `rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.erfi]

/-- RUBI 7.2.6 #12 where the square root of `b` has a value and is not 0. -/
def rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int 2) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  excluded := [(.var "x")]
  priority := 207249
  description := "RUBI 7.2.6 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:12" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#12"

/-- The heads `rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

/-- RUBI 7.2.6 #13 -/
def rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int (-2)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207250
  description := "RUBI 7.2.6 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:13" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#13"

/-- The heads `rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.erfi]

/-- RUBI 7.2.6 #13 where the square root of `b` has a value and is not 0. -/
def rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int (-2)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  priority := 207250
  description := "RUBI 7.2.6 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:13" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#13"

/-- The heads `rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

end

end OSR.Rubi
