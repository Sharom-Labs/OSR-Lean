module

public import OSR.Heads.IncompleteGamma
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.6 Gamma functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.6 #1 -/
def rubi08_06Rule001IncompleteGammaClosedForm : CalculusRule where
  id := "integration.rubi08_06Rule001IncompleteGammaClosedForm"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:1"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))))
  independent := ["n", "a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207987
  description := "RUBI 8.6 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:1" "8 Special functions/8.6 Gamma functions.m#1"

/-- The heads `rubi08_06Rule001IncompleteGammaClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule001IncompleteGammaClosedForm.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #3 -/
def rubi08_06Rule004IncompleteGammaOverXReduction : CalculusRule where
  id := "integration.rubi08_06Rule004IncompleteGammaOverXReduction"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "b") (.var "x"))]))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1)))))]
  independent := ["n", "b"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "b") (.int 0)]
  priority := 207989
  description := "RUBI 8.6 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:3" "8 Special functions/8.6 Gamma functions.m#3"

/-- The heads `rubi08_06Rule004IncompleteGammaOverXReduction` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule004IncompleteGammaOverXReduction.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #4 -/
def rubi08_06Rule005IncompleteGammaOverXReduction : CalculusRule where
  id := "integration.rubi08_06Rule005IncompleteGammaOverXReduction"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1)))))]
  independent := ["n", "b"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "b") (.int 0)]
  priority := 207990
  description := "RUBI 8.6 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:4" "8 Special functions/8.6 Gamma functions.m#4"

/-- The heads `rubi08_06Rule005IncompleteGammaOverXReduction` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule005IncompleteGammaOverXReduction.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #6 -/
def rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm : CalculusRule where
  id := "integration.rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m"))) (.int (-1)))))
  independent := ["d", "m", "n", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207992
  description := "RUBI 8.6 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:6" "8 Special functions/8.6 Gamma functions.m#6"

/-- The heads `rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #6 for `n` that is not `1`, `2`, …. -/
def rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)), (.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m"))) (.int (-1)))))
  independent := ["d", "m", "n", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .or (.nint (.var "n")) (.ge (.int 0) (.var "n"))]
  priority := 207992
  description := "RUBI 8.6 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:6" "8 Special functions/8.6 Gamma functions.m#6"

/-- The heads `rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule007XPowerTimesIncompleteGammaClosedFormNondegenerate.heads : List HeadSemantics := rubi08_06Rule007XPowerTimesIncompleteGammaClosedForm.heads

/-- RUBI 8.6 #7 -/
def rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution : CalculusRule where
  id := "integration.rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "b") (.int (-1)))) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.var "x")]))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207993
  description := "RUBI 8.6 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:7" "8 Special functions/8.6 Gamma functions.m#7"

/-- The heads `rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule008LinearPowerTimesIncompleteGammaSubstitution.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #8 -/
def rubi08_06Rule009IncompleteGammaOverLinearExpansion : CalculusRule where
  id := "integration.rubi08_06Rule009IncompleteGammaOverLinearExpansion"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .exp (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.int (-1))))),
    ("I2", (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["n", "a", "b", "c", "d"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 207994
  description := "RUBI 8.6 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:8" "8 Special functions/8.6 Gamma functions.m#8"

/-- The heads `rubi08_06Rule009IncompleteGammaOverLinearExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule009IncompleteGammaOverLinearExpansion.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #9 -/
def rubi08_06Rule011LinearPowerTimesIncompleteGammaUnevaluated : CalculusRule where
  id := "integration.rubi08_06Rule011LinearPowerTimesIncompleteGammaUnevaluated"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["c", "d", "m", "n", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207996
  description := "RUBI 8.6 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:9" "8 Special functions/8.6 Gamma functions.m#9"

/-- The heads `rubi08_06Rule011LinearPowerTimesIncompleteGammaUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule011LinearPowerTimesIncompleteGammaUnevaluated.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #18 -/
def rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:18"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))
  result := (.app2 .add (.app2 .mul (.var "x") (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d"))) (.int (-1)))))]
  independent := ["p", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 208006
  description := "RUBI 8.6 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:18" "8 Special functions/8.6 Gamma functions.m#18"

/-- The heads `rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #19 -/
def rubi08_06Rule022IncompleteGammaOfLinearInLogOfXPowerOverXClosedForm : CalculusRule where
  id := "integration.rubi08_06Rule022IncompleteGammaOfLinearInLogOfXPowerOverXClosedForm"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  independent := ["p", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208007
  description := "RUBI 8.6 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:19" "8 Special functions/8.6 Gamma functions.m#19"

/-- The heads `rubi08_06Rule022IncompleteGammaOfLinearInLogOfXPowerOverXClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule022IncompleteGammaOfLinearInLogOfXPowerOverXClosedForm.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #20 -/
def rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["e", "m", "p", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))),
    (.app2 .mul (.var "e") (.var "x"))]
  priority := 208008
  description := "RUBI 8.6 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:20" "8 Special functions/8.6 Gamma functions.m#20"

/-- The heads `rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #20 for `m` that is not an integer and `p` that is not `1`, `2`, …. -/
def rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["e", "m", "p", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .nint (.var "m")]
  excluded := [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]
  priority := 208008
  description := "RUBI 8.6 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:20" "8 Special functions/8.6 Gamma functions.m#20"

/-- The heads `rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionNondegenerate.heads : List HeadSemantics := rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.heads

/-- RUBI 8.6 #20 for an integer `b d n`: only the branch cut of `ln(c x^n)` is left out. -/
def rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionIntegerShiftCase : CalculusRule where
  id := "integration.rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionIntegerShiftCase"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "b") (.var "d")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["e", "m", "p", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))]
  excluded := [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 208008
  description := "RUBI 8.6 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:20" "8 Special functions/8.6 Gamma functions.m#20"

/-- The heads `rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionIntegerShiftCase` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionIntegerShiftCase.heads : List HeadSemantics := rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction.heads

/-- RUBI 8.6 #21 -/
def rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:21"
  shape := .antiderivSubst; x := "x"
  body := (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))]))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))])))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["p", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208009
  description := "RUBI 8.6 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:21" "8 Special functions/8.6 Gamma functions.m#21"

/-- The heads `rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule024IncompleteGammaOfLinearInLogOfLinearPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

/-- RUBI 8.6 #22 -/
def rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.6 Gamma functions:22"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))])))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.var "p"), (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["g", "h", "m", "p", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208010
  description := "RUBI 8.6 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.6 Gamma functions:22" "8 Special functions/8.6 Gamma functions.m#22"

/-- The heads `rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_06Rule025LinearPowerTimesIncompleteGammaOfLinearInLogOfLinearPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.incompleteGamma]

end

end OSR.Rubi
