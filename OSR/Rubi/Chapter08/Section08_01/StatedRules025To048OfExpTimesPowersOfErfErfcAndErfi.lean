module

public import OSR.Heads.Erfc
public import OSR.Heads.Erfi
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.1 Error functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.1 #25 -/
def rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution : CalculusRule where
  id := "integration.rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.1 Error functions:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.var "c")) (.app2 .root (.const .pi) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["c", "d", "b", "n"]
  conditions := [.eq (.var "d") (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207803
  description := "RUBI 8.1 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:25" "8 Special functions/8.1 Error functions.m#25"

/-- The heads `rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule025ExpOfQuadraticBinomialTimesErfPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #26 -/
def rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution : CalculusRule where
  id := "integration.rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.1 Error functions:26"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.var "c"))) (.app2 .root (.const .pi) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["c", "d", "b", "n"]
  conditions := [.eq (.var "d") (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207804
  description := "RUBI 8.1 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:26" "8 Special functions/8.1 Error functions.m#26"

/-- The heads `rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule026ExpOfQuadraticBinomialTimesErfcPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #27 -/
def rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution : CalculusRule where
  id := "integration.rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.1 Error functions:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.var "c")) (.app2 .root (.const .pi) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "n")))]
  substs := [("I1", (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))]
  independent := ["c", "d", "b", "n"]
  conditions := [.eq (.var "d") (.pow (.var "b") (.int 2)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207805
  description := "RUBI 8.1 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:27" "8 Special functions/8.1 Error functions.m#27"

/-- The heads `rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule027ExpOfQuadraticBinomialTimesErfiPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #29 -/
def rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion : CalculusRule where
  id := "integration.rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.var "I1") (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.var "d") (.pow (.var "b") (.int 2)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207807
  description := "RUBI 8.1 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:29" "8 Special functions/8.1 Error functions.m#29"

/-- The heads `rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule029ExpOfQuadraticBinomialTimesErfcExpansion.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.erfc]

/-- RUBI 8.1 #31 -/
def rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207809
  description := "RUBI 8.1 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:31" "8 Special functions/8.1 Error functions.m#31"

/-- The heads `rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule031ExpOfQuadraticBinomialTimesErfPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #32 -/
def rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207810
  description := "RUBI 8.1 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:32" "8 Special functions/8.1 Error functions.m#32"

/-- The heads `rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule032ExpOfQuadraticBinomialTimesErfcPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #33 -/
def rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["c", "d", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207811
  description := "RUBI 8.1 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:33" "8 Special functions/8.1 Error functions.m#33"

/-- The heads `rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule033ExpOfQuadraticBinomialTimesErfiPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #34 -/
def rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction : CalculusRule where
  id := "integration.rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207812
  description := "RUBI 8.1 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:34" "8 Special functions/8.1 Error functions.m#34"

/-- The heads `rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule034XTimesExpOfQuadraticBinomialTimesErfReduction.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #35 -/
def rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction : CalculusRule where
  id := "integration.rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207813
  description := "RUBI 8.1 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:35" "8 Special functions/8.1 Error functions.m#35"

/-- The heads `rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule035XTimesExpOfQuadraticBinomialTimesErfcReduction.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #36 -/
def rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction : CalculusRule where
  id := "integration.rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.var "d")) (.pow (.var "x") (.int 2))))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207814
  description := "RUBI 8.1 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:36" "8 Special functions/8.1 Error functions.m#36"

/-- The heads `rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule036XTimesExpOfQuadraticBinomialTimesErfiReduction.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #37 -/
def rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction : CalculusRule where
  id := "integration.rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207815
  description := "RUBI 8.1 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:37" "8 Special functions/8.1 Error functions.m#37"

/-- The heads `rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule037XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #38 -/
def rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction : CalculusRule where
  id := "integration.rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207816
  description := "RUBI 8.1 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:38" "8 Special functions/8.1 Error functions.m#38"

/-- The heads `rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule038XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #39 -/
def rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction : CalculusRule where
  id := "integration.rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.var "d")) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207817
  description := "RUBI 8.1 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:39" "8 Special functions/8.1 Error functions.m#39"

/-- The heads `rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule039XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #41 -/
def rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion : CalculusRule where
  id := "integration.rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.var "I1") (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.var "d") (.pow (.var "b") (.int 2)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207819
  description := "RUBI 8.1 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:41" "8 Special functions/8.1 Error functions.m#41"

/-- The heads `rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule041ExpOfQuadraticBinomialTimesErfcOverXExpansion.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.erfc]

/-- RUBI 8.1 #43 -/
def rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction : CalculusRule where
  id := "integration.rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207821
  description := "RUBI 8.1 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:43" "8 Special functions/8.1 Error functions.m#43"

/-- The heads `rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule043XPowerTimesExpOfQuadraticBinomialTimesErfReduction.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #44 -/
def rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction : CalculusRule where
  id := "integration.rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.var "d")))) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207822
  description := "RUBI 8.1 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:44" "8 Special functions/8.1 Error functions.m#44"

/-- The heads `rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule044XPowerTimesExpOfQuadraticBinomialTimesErfcReduction.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #45 -/
def rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction : CalculusRule where
  id := "integration.rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction"; legacyId := some "rubi:8 Special functions/8.1 Error functions:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .add (.pow (.var "b") (.int 2)) (.var "d")) (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))]
  independent := ["m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207823
  description := "RUBI 8.1 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:45" "8 Special functions/8.1 Error functions.m#45"

/-- The heads `rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule045XPowerTimesExpOfQuadraticBinomialTimesErfiReduction.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #46 -/
def rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207824
  description := "RUBI 8.1 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:46" "8 Special functions/8.1 Error functions.m#46"

/-- The heads `rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule046XPowerTimesExpOfQuadraticBinomialTimesErfPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #47 -/
def rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207825
  description := "RUBI 8.1 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:47" "8 Special functions/8.1 Error functions.m#47"

/-- The heads `rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule047XPowerTimesExpOfQuadraticBinomialTimesErfcPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #48 -/
def rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated : CalculusRule where
  id := "integration.rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated"; legacyId := some "rubi:8 Special functions/8.1 Error functions:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))) (.pow (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "n"))))]
  independent := ["e", "m", "c", "d", "a", "b", "n"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207826
  description := "RUBI 8.1 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:48" "8 Special functions/8.1 Error functions.m#48"

/-- The heads `rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule048XPowerTimesExpOfQuadraticBinomialTimesErfiPowerUnevaluated.heads : List HeadSemantics := [OSR.Heads.erfi]

end

end OSR.Rubi
