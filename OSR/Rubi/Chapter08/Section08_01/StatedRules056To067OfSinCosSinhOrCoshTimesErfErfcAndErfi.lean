module

public import OSR.Heads.Erfc
public import OSR.Heads.Erfi
public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.1 Error functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.1 #56 -/
def rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion : CalculusRule where
  id := "integration.rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207834
  description := "RUBI 8.1 #56"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:56" "8 Special functions/8.1 Error functions.m#56"

/-- The heads `rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erf]

/-- RUBI 8.1 #57 -/
def rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion : CalculusRule where
  id := "integration.rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207835
  description := "RUBI 8.1 #57"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:57" "8 Special functions/8.1 Error functions.m#57"

/-- The heads `rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erfc]

/-- RUBI 8.1 #58 -/
def rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion : CalculusRule where
  id := "integration.rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207836
  description := "RUBI 8.1 #58"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:58" "8 Special functions/8.1 Error functions.m#58"

/-- The heads `rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erfi]

/-- RUBI 8.1 #59 -/
def rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion : CalculusRule where
  id := "integration.rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207837
  description := "RUBI 8.1 #59"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:59" "8 Special functions/8.1 Error functions.m#59"

/-- The heads `rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erf]

/-- RUBI 8.1 #60 -/
def rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion : CalculusRule where
  id := "integration.rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207838
  description := "RUBI 8.1 #60"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:60" "8 Special functions/8.1 Error functions.m#60"

/-- The heads `rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erfc]

/-- RUBI 8.1 #61 -/
def rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion : CalculusRule where
  id := "integration.rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207839
  description := "RUBI 8.1 #61"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:61" "8 Special functions/8.1 Error functions.m#61"

/-- The heads `rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.erfi]

/-- RUBI 8.1 #62 -/
def rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion : CalculusRule where
  id := "integration.rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207840
  description := "RUBI 8.1 #62"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:62" "8 Special functions/8.1 Error functions.m#62"

/-- The heads `rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule062SinhOfQuadraticBinomialTimesErfExpansion.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #63 -/
def rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion : CalculusRule where
  id := "integration.rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207841
  description := "RUBI 8.1 #63"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:63" "8 Special functions/8.1 Error functions.m#63"

/-- The heads `rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule063SinhOfQuadraticBinomialTimesErfcExpansion.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #64 -/
def rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion : CalculusRule where
  id := "integration.rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207842
  description := "RUBI 8.1 #64"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:64" "8 Special functions/8.1 Error functions.m#64"

/-- The heads `rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule064SinhOfQuadraticBinomialTimesErfiExpansion.heads : List HeadSemantics := [OSR.Heads.erfi]

/-- RUBI 8.1 #65 -/
def rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion : CalculusRule where
  id := "integration.rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207843
  description := "RUBI 8.1 #65"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:65" "8 Special functions/8.1 Error functions.m#65"

/-- The heads `rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule065CoshOfQuadraticBinomialTimesErfExpansion.heads : List HeadSemantics := [OSR.Heads.erf]

/-- RUBI 8.1 #66 -/
def rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion : CalculusRule where
  id := "integration.rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfc"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207844
  description := "RUBI 8.1 #66"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:66" "8 Special functions/8.1 Error functions.m#66"

/-- The heads `rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule066CoshOfQuadraticBinomialTimesErfcExpansion.heads : List HeadSemantics := [OSR.Heads.erfc]

/-- RUBI 8.1 #67 -/
def rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion : CalculusRule where
  id := "integration.rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion"; legacyId := some "rubi:8 Special functions/8.1 Error functions:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))),
    ("I2", (.app2 .mul (.app1 .exp (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))))]
  independent := ["c", "d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int 4)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207845
  description := "RUBI 8.1 #67"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:8 Special functions/8.1 Error functions:67" "8 Special functions/8.1 Error functions.m#67"

/-- The heads `rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion` uses, with their registered meanings. -/
noncomputable def rubi08_01Rule067CoshOfQuadraticBinomialTimesErfiExpansion.heads : List HeadSemantics := [OSR.Heads.erfi]

end

end OSR.Rubi
