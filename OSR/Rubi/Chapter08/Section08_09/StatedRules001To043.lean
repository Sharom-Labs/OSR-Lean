module

public import OSR.Heads.Erfi
public import OSR.Heads.ProductLog
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.9 Product logarithm function: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.9 #1 -/
def rubi08_09Rule001PowerOfProductLogOfLinearReduction : CalculusRule where
  id := "integration.rubi08_09Rule001PowerOfProductLogOfLinearReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "p") (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.int 1) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.int (-1)))))]
  independent := ["c", "a", "b", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208042
  description := "RUBI 8.9 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:1" "8 Special functions/8.9 Product logarithm function.m#1"

/-- The heads `rubi08_09Rule001PowerOfProductLogOfLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule001PowerOfProductLogOfLinearReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #2 -/
def rubi08_09Rule002PowerOfProductLogOfLinearReduction : CalculusRule where
  id := "integration.rubi08_09Rule002PowerOfProductLogOfLinearReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p")) (.pow (.app2 .add (.int 1) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.int (-1)))))]
  independent := ["c", "a", "b", "p"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 208043
  description := "RUBI 8.9 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:2" "8 Special functions/8.9 Product logarithm function.m#2"

/-- The heads `rubi08_09Rule002PowerOfProductLogOfLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule002PowerOfProductLogOfLinearReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #3 -/
def rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution : CalculusRule where
  id := "integration.rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.var "x")]))) (.var "p")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.var "f") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["e", "f", "m", "c", "a", "b", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208044
  description := "RUBI 8.9 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:3" "8 Special functions/8.9 Product logarithm function.m#3"

/-- The heads `rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule003LinearPowerTimesPowerOfProductLogOfLinearSubstitution.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #4 -/
def rubi08_09Rule004PowerOfProductLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_09Rule004PowerOfProductLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "p")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")) (.pow (.app2 .add (.int 1) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.int (-1)))))]
  independent := ["c", "a", "n", "p"]
  conditions := [.or (.eq (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.eq (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1))) (.eq (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (-1))),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208045
  description := "RUBI 8.9 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:4" "8 Special functions/8.9 Product logarithm function.m#4"

/-- The heads `rubi08_09Rule004PowerOfProductLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule004PowerOfProductLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #5 -/
def rubi08_09Rule005PowerOfProductLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_09Rule005PowerOfProductLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.int 1) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.int (-1)))))]
  independent := ["c", "a", "n", "p"]
  conditions := [.or (.int (.var "p")) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "p")) (.eq (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.int (-1))),
    .or (.eq (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int (-1))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.eq (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int (-1))) (.eq (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.int (-1))),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208046
  description := "RUBI 8.9 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:5" "8 Special functions/8.9 Product logarithm function.m#5"

/-- The heads `rubi08_09Rule005PowerOfProductLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule005PowerOfProductLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #6 -/
def rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:6"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))]))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "a", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208047
  description := "RUBI 8.9 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:6" "8 Special functions/8.9 Product logarithm function.m#6"

/-- The heads `rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #7 -/
def rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))) (.pow (.app2 .add (.int 1) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.int (-1)))))]
  independent := ["m", "c", "a", "n", "p"]
  conditions := [.ne (.var "m") (.int (-1)),
    .or (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.int 1))),
    .or (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.int 1)) (.int 0)),
    .or (.int (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))))) (.nint (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))))) (.int (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.int 1))),
    .or (.int (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))))) (.gt (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.int 1)) (.int 0)),
    .or (.gt (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int 0)) (.nint (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.gt (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int 0)) (.int (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.int 1))),
    .or (.gt (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int 0)) (.gt (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.int 1)) (.int 0)),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208048
  description := "RUBI 8.9 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:7" "8 Special functions/8.9 Product logarithm function.m#7"

/-- The heads `rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule007XPowerTimesPowerOfProductLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #8 -/
def rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.int 1) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.int (-1)))))]
  independent := ["m", "c", "a", "n", "p"]
  conditions := [.or (.or (.eq (.var "m") (.int (-1))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.nint (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.int (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.nint (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.int (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.int (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.gt (.int 0) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.nint (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.gt (.int 0) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))),
    .or (.or (.eq (.var "m") (.int (-1))) (.gt (.int 0) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208049
  description := "RUBI 8.9 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:8" "8 Special functions/8.9 Product logarithm function.m#8"

/-- The heads `rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule008XPowerTimesPowerOfProductLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #9 -/
def rubi08_09Rule009XPowerTimesProductLogPowerExpansion : CalculusRule where
  id := "integration.rubi08_09Rule009XPowerTimesProductLogPowerExpansion"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.fn "p" (.args [(.var "x")]))))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.fn "p" (.args [(.var "x")])))) (.pow (.app2 .add (.int 1) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.app2 .add (.fn "p" (.args [(.var "x")])) (.int 1)))) (.pow (.app2 .add (.int 1) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.int (-1)))))]
  independent := ["m", "c", "a"]
  conditions := [.ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 208050
  description := "RUBI 8.9 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:9" "8 Special functions/8.9 Product logarithm function.m#9"

/-- The heads `rubi08_09Rule009XPowerTimesProductLogPowerExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule009XPowerTimesProductLogPowerExpansion.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #10 -/
def rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))]))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "c", "a", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 208051
  description := "RUBI 8.9 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:10" "8 Special functions/8.9 Product logarithm function.m#10"

/-- The heads `rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #11 -/
def rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.int (-1))))
  independent := ["d", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208052
  description := "RUBI 8.9 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:11" "8 Special functions/8.9 Product logarithm function.m#11"

/-- The heads `rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule011OneOverLinearInProductLogOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #12 -/
def rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction : CalculusRule where
  id := "integration.rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "x")) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1)))))]
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208053
  description := "RUBI 8.9 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:12" "8 Special functions/8.9 Product logarithm function.m#12"

/-- The heads `rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule012ProductLogOfLinearOverLinearInProductLogOfLinearReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #13 -/
def rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction : CalculusRule where
  id := "integration.rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "p")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1)))))]
  independent := ["c", "a", "b", "p", "d"]
  conditions := [.gt (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208054
  description := "RUBI 8.9 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:13" "8 Special functions/8.9 Product logarithm function.m#13"

/-- The heads `rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule013PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #15 -/
def rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.int 2)) (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.var "c")) (.int 2)) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.int 2)) (.pow (.app2 .root (.var "c") (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.int (-1))))
  independent := ["c", "a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .root (.var "c") (.int 2)) (.int 0)]
  priority := 208056
  description := "RUBI 8.9 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:15" "8 Special functions/8.9 Product logarithm function.m#15"

/-- The heads `rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule015OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.erfi, OSR.Heads.productLog]

/-- RUBI 8.9 #16 -/
def rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.int 2)) (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.var "c")) (.int 2)) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.int (-1))))
  independent := ["c", "a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int 0)]
  priority := 208057
  description := "RUBI 8.9 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:16" "8 Special functions/8.9 Product logarithm function.m#16"

/-- The heads `rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule016OneOverProductOfSqrtOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.productLog]

/-- RUBI 8.9 #17 -/
def rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction : CalculusRule where
  id := "integration.rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1)))))]
  independent := ["c", "a", "b", "p", "d"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208058
  description := "RUBI 8.9 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:17" "8 Special functions/8.9 Product logarithm function.m#17"

/-- The heads `rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule017PowerOfProductLogOfLinearOverLinearInProductLogOfLinearReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #19 -/
def rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution : CalculusRule where
  id := "integration.rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.var "x")])))) (.int (-1)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.var "f") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["e", "f", "m", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208060
  description := "RUBI 8.9 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:19" "8 Special functions/8.9 Product logarithm function.m#19"

/-- The heads `rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule019LinearPowerOverLinearInProductLogOfLinearSubstitution.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #20 -/
def rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution : CalculusRule where
  id := "integration.rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.var "x")]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.var "x")])))) (.int (-1)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.var "f") (.var "x"))) (.var "m"))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["e", "f", "m", "c", "a", "b", "p", "d"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208061
  description := "RUBI 8.9 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:20" "8 Special functions/8.9 Product logarithm function.m#20"

/-- The heads `rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule020LinearPowerTimesPowerOfProductLogOfLinearOverLinearInProductLogOfLinearSubstitution.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #21 -/
def rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))]))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "a", "n"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 208062
  description := "RUBI 8.9 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:21" "8 Special functions/8.9 Product logarithm function.m#21"

/-- The heads `rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #22 -/
def rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:22"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "d") (.int (-1))))
  independent := ["c", "a", "n", "p", "d"]
  conditions := [.eq (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208063
  description := "RUBI 8.9 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:22" "8 Special functions/8.9 Product logarithm function.m#22"

/-- The heads `rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule022PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #24 -/
def rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.const .pi) (.var "c")) (.var "n")) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.pow (.var "c") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.var "c") (.var "n")) (.int 2)) (.int (-1))))])))
  independent := ["c", "a", "n", "p", "d"]
  conditions := [.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .eq (.var "p") (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1))))),
    .ne (.app2 .root (.app2 .mul (.var "c") (.var "n")) (.int 2)) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208065
  description := "RUBI 8.9 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:24" "8 Special functions/8.9 Product logarithm function.m#24"

/-- The heads `rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule024PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.erfi, OSR.Heads.productLog]

/-- RUBI 8.9 #25 -/
def rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.var "c")) (.var "n")) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.pow (.var "c") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "n")) (.int 2)) (.int (-1))))])))
  independent := ["c", "a", "n", "p", "d"]
  conditions := [.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .eq (.var "p") (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1))))),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "n")) (.int 2)) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208066
  description := "RUBI 8.9 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:25" "8 Special functions/8.9 Product logarithm function.m#25"

/-- The heads `rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule025PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.productLog]

/-- RUBI 8.9 #26 -/
def rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 1))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1)))))]
  independent := ["c", "a", "n", "p", "d"]
  conditions := [.gt (.var "n") (.int 0),
    .gt (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208067
  description := "RUBI 8.9 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:26" "8 Special functions/8.9 Product logarithm function.m#26"

/-- The heads `rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule026PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #27 -/
def rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1)))))]
  independent := ["c", "a", "n", "p", "d"]
  conditions := [.gt (.var "n") (.int 0),
    .gt (.int 0) (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1)),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208068
  description := "RUBI 8.9 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:27" "8 Special functions/8.9 Product logarithm function.m#27"

/-- The heads `rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule027PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #28 -/
def rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))]))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))]))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "a", "n", "p", "d"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208069
  description := "RUBI 8.9 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:28" "8 Special functions/8.9 Product logarithm function.m#28"

/-- The heads `rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #29 -/
def rubi08_09Rule029XPowerOverLinearInProductLogReduction : CalculusRule where
  id := "integration.rubi08_09Rule029XPowerOverLinearInProductLogReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])) (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))))) (.int (-1)))))]
  independent := ["m", "d", "a"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 208070
  description := "RUBI 8.9 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:29" "8 Special functions/8.9 Product logarithm function.m#29"

/-- The heads `rubi08_09Rule029XPowerOverLinearInProductLogReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule029XPowerOverLinearInProductLogReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #30 -/
def rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:30"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))))) (.int (-1))))
  result := (.app2 .mul (.app1 .ln (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.pow (.var "d") (.int (-1))))
  independent := ["d", "a"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0)]
  offCutReal := [(.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))]
  offCutComplex := [(.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))]
  priority := 208071
  description := "RUBI 8.9 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:30" "8 Special functions/8.9 Product logarithm function.m#30"

/-- The heads `rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule030OneOverProductOfXAndLinearInProductLogClosedForm.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #31 -/
def rubi08_09Rule031XPowerOverLinearInProductLogReduction : CalculusRule where
  id := "integration.rubi08_09Rule031XPowerOverLinearInProductLogReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.var "x"))])))) (.int (-1)))))]
  independent := ["m", "d", "a"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 208072
  description := "RUBI 8.9 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:31" "8 Special functions/8.9 Product logarithm function.m#31"

/-- The heads `rubi08_09Rule031XPowerOverLinearInProductLogReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule031XPowerOverLinearInProductLogReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #33 -/
def rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:33"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))))) (.int (-1))))
  result := (.app2 .mul (.app1 .ln (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1))))
  independent := ["d", "a", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))]
  priority := 208074
  description := "RUBI 8.9 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:33" "8 Special functions/8.9 Product logarithm function.m#33"

/-- The heads `rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #33 for `a > 0` and `n` that is not an integer. -/
def rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormNondegenerate"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:33"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))))) (.int (-1))))
  result := (.app2 .mul (.app1 .ln (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1))))
  independent := ["d", "a", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .gt (.var "a") (.int 0),
    .nint (.var "n")]
  priority := 208074
  description := "RUBI 8.9 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:33" "8 Special functions/8.9 Product logarithm function.m#33"

/-- The heads `rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormNondegenerate.heads : List HeadSemantics := rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm.heads

/-- RUBI 8.9 #34 -/
def rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:34"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))]))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "a", "n"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 208075
  description := "RUBI 8.9 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:34" "8 Special functions/8.9 Product logarithm function.m#34"

/-- The heads `rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #35 -/
def rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:35"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))))) (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.var "p")) (.int (-1))))
  independent := ["c", "a", "n", "p", "d"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208076
  description := "RUBI 8.9 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:35" "8 Special functions/8.9 Product logarithm function.m#35"

/-- The heads `rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule035PowerOfProductLogOfXPowerOverProductOfXAndLinearInProductLogOfXPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #36 -/
def rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:36"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["m", "c", "a", "n", "p", "d"]
  conditions := [.ne (.var "m") (.int (-1)),
    .eq (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208077
  description := "RUBI 8.9 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:36" "8 Special functions/8.9 Product logarithm function.m#36"

/-- The heads `rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule036XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #38 -/
def rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:38"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.var "c") (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.app2 .root (.app2 .mul (.app2 .mul (.const .pi) (.var "c")) (.pow (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.var "c") (.pow (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1))))
  independent := ["m", "c", "a", "n", "p", "d"]
  conditions := [.ne (.var "m") (.int (-1)),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .eq (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.int (-1)),
    .ne (.app2 .root (.app2 .mul (.var "c") (.pow (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.int 2)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208079
  description := "RUBI 8.9 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:38" "8 Special functions/8.9 Product logarithm function.m#38"

/-- The heads `rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule038XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.productLog]

/-- RUBI 8.9 #39 -/
def rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:39"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.var "c") (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.var "c")) (.pow (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1))))
  independent := ["m", "c", "a", "n", "p", "d"]
  conditions := [.ne (.var "m") (.int (-1)),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .eq (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.int (-1)),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.int 2)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208080
  description := "RUBI 8.9 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:39" "8 Special functions/8.9 Product logarithm function.m#39"

/-- The heads `rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule039XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.erfi, OSR.Heads.productLog]

/-- RUBI 8.9 #40 -/
def rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.int 1))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1)))))]
  independent := ["m", "c", "a", "n", "p", "d"]
  conditions := [.ne (.var "m") (.int (-1)),
    .gt (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.int 1),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208081
  description := "RUBI 8.9 #40"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:40" "8 Special functions/8.9 Product logarithm function.m#40"

/-- The heads `rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule040XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #41 -/
def rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1)))))]
  independent := ["m", "c", "a", "n", "p", "d"]
  conditions := [.ne (.var "m") (.int (-1)),
    .gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208082
  description := "RUBI 8.9 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:41" "8 Special functions/8.9 Product logarithm function.m#41"

/-- The heads `rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule041XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerReduction.heads : List HeadSemantics := [OSR.Heads.productLog]

/-- RUBI 8.9 #43 -/
def rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution"; legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:43"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))])))) (.int (-1))))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))]))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.app2 .add (.var "d") (.app2 .mul (.var "d") (.head ⟨"rubi1", "ProductLog"⟩ (.args [(.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))]))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "c", "a", "n", "p", "d"]
  conditions := [.ne (.var "m") (.int (-1)),
    .int (.var "m"),
    .gt (.int 0) (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 208084
  description := "RUBI 8.9 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.9 Product logarithm function:43" "8 Special functions/8.9 Product logarithm function.m#43"

/-- The heads `rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.productLog]

end

end OSR.Rubi
