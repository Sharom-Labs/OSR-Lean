module

public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.12 (e x)^m (a+b sin(c+d x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.12 #5 -/
def rubi04_01_12Rule005SinOfBinomialInLinearExpansion : CalculusRule where
  id := "integration.rubi04_01_12Rule005SinOfBinomialInLinearExpansion"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))),
    ("I2", (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.var "d") (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))]
  independent := ["c", "d", "e", "f", "n"]
  conditions := []
  priority := 204563
  description := "RUBI 4.1.12 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:5" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#5"

/-- The heads `rubi04_01_12Rule005SinOfBinomialInLinearExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule005SinOfBinomialInLinearExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.1.12 #6 -/
def rubi04_01_12Rule006CosOfBinomialInLinearExpansion : CalculusRule where
  id := "integration.rubi04_01_12Rule006CosOfBinomialInLinearExpansion"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))),
    ("I2", (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.var "d") (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))]
  independent := ["c", "d", "e", "f", "n"]
  conditions := []
  priority := 204564
  description := "RUBI 4.1.12 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:6" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#6"

/-- The heads `rubi04_01_12Rule006CosOfBinomialInLinearExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule006CosOfBinomialInLinearExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.1.12 #7 -/
def rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.var "n") (.int 1)]
  priority := 204565
  description := "RUBI 4.1.12 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:7" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#7"

/-- The heads `rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #8 -/
def rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.var "n") (.int 1)]
  priority := 204566
  description := "RUBI 4.1.12 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:8" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#8"

/-- The heads `rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #89 -/
def rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:89"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n")))))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204571
  description := "RUBI 4.1.12 #89"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:89" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#89"

/-- The heads `rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 4.1.12 #90 -/
def rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:90"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n")))))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204572
  description := "RUBI 4.1.12 #90"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:90" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#90"

/-- The heads `rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 4.1.12 #13 -/
def rubi04_01_12Rule015SinOfBinomialInLinearExpansion : CalculusRule where
  id := "integration.rubi04_01_12Rule015SinOfBinomialInLinearExpansion"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))),
    ("I2", (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.var "d") (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))]
  independent := ["c", "d", "e", "f", "n"]
  conditions := []
  priority := 204573
  description := "RUBI 4.1.12 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:13" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#13"

/-- The heads `rubi04_01_12Rule015SinOfBinomialInLinearExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule015SinOfBinomialInLinearExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.1.12 #14 -/
def rubi04_01_12Rule016CosOfBinomialInLinearExpansion : CalculusRule where
  id := "integration.rubi04_01_12Rule016CosOfBinomialInLinearExpansion"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))))),
    ("I2", (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.var "d") (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))]
  independent := ["c", "d", "e", "f", "n"]
  conditions := []
  priority := 204574
  description := "RUBI 4.1.12 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:14" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#14"

/-- The heads `rubi04_01_12Rule016CosOfBinomialInLinearExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule016CosOfBinomialInLinearExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.1.12 #15 -/
def rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1)]
  priority := 204575
  description := "RUBI 4.1.12 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:15" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#15"

/-- The heads `rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #16 -/
def rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1)]
  priority := 204576
  description := "RUBI 4.1.12 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:16" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#16"

/-- The heads `rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #29 -/
def rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting : CalculusRule where
  id := "integration.rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .or (.int (.var "m")) (.gt (.var "e") (.int 0))]
  priority := 204589
  description := "RUBI 4.1.12 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:29" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#29"

/-- The heads `rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #30 -/
def rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting : CalculusRule where
  id := "integration.rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .or (.int (.var "m")) (.gt (.var "e") (.int 0))]
  priority := 204590
  description := "RUBI 4.1.12 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:30" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#30"

/-- The heads `rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #37 -/
def rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion : CalculusRule where
  id := "integration.rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.var "x") (.var "n"))))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.var "d") (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.var "x") (.var "n")))))))]
  independent := ["e", "m", "c", "d", "n"]
  conditions := []
  priority := 204597
  description := "RUBI 4.1.12 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:37" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#37"

/-- The heads `rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.1.12 #38 -/
def rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion : CalculusRule where
  id := "integration.rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.var "x") (.var "n"))))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.var "d") (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.var "x") (.var "n")))))))]
  independent := ["e", "m", "c", "d", "n"]
  conditions := []
  priority := 204598
  description := "RUBI 4.1.12 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:38" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#38"

/-- The heads `rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.1.12 #85 -/
def rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:85"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n")))) (.pow (.pow (.var "e") (.var "n")) (.int (-1)))))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .rat (.var "m"),
    .nint (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204609
  description := "RUBI 4.1.12 #85"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:85" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#85"

/-- The heads `rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 4.1.12 #86 -/
def rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:86"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n")))) (.pow (.pow (.var "e") (.var "n")) (.int (-1)))))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .rat (.var "m"),
    .nint (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204610
  description := "RUBI 4.1.12 #86"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:86" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#86"

/-- The heads `rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 4.1.12 #49 -/
def rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 204611
  description := "RUBI 4.1.12 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:49" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#49"

/-- The heads `rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #50 -/
def rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 204612
  description := "RUBI 4.1.12 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:50" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#50"

/-- The heads `rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #87 -/
def rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:87"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .mul (.pow (.var "e") (.var "n")) (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n")))) (.int (-1)))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))) (.int (-1)))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .rat (.var "m"),
    .nint (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204619
  description := "RUBI 4.1.12 #87"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:87" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#87"

/-- The heads `rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 4.1.12 #88 -/
def rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:88"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .mul (.pow (.var "e") (.var "n")) (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n")))) (.int (-1)))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))) (.int (-1)))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .rat (.var "m"),
    .nint (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204620
  description := "RUBI 4.1.12 #88"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:88" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#88"

/-- The heads `rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 4.1.12 #57 -/
def rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:57"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.pow (.var "x") (.int (-1))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .nrat (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204621
  description := "RUBI 4.1.12 #57"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:57" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#57"

/-- The heads `rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #57 for a positive `e`. -/
def rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:57"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.pow (.var "x") (.int (-1))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .nrat (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.var "e") (.int 0)]
  priority := 204621
  description := "RUBI 4.1.12 #57"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:57" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#57"

/-- The heads `rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionNondegenerate.heads : List HeadSemantics := rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads

/-- RUBI 4.1.12 #58 -/
def rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:58"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.pow (.var "x") (.int (-1))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .nrat (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204622
  description := "RUBI 4.1.12 #58"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:58" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#58"

/-- The heads `rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #58 for a positive `e`. -/
def rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:58"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.pow (.var "x") (.int (-1))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .nrat (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.var "e") (.int 0)]
  priority := 204622
  description := "RUBI 4.1.12 #58"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:58" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#58"

/-- The heads `rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionNondegenerate.heads : List HeadSemantics := rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads

/-- RUBI 4.1.12 #91 -/
def rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:91"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n")))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204623
  description := "RUBI 4.1.12 #91"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:91" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#91"

/-- The heads `rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 4.1.12 #92 -/
def rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:92"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n")))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204624
  description := "RUBI 4.1.12 #92"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:92" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#92"

/-- The heads `rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 4.1.12 #59 -/
def rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting : CalculusRule where
  id := "integration.rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .or (.int (.var "m")) (.gt (.var "e") (.int 0))]
  priority := 204625
  description := "RUBI 4.1.12 #59"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:59" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#59"

/-- The heads `rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #60 -/
def rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting : CalculusRule where
  id := "integration.rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .or (.int (.var "m")) (.gt (.var "e") (.int 0))]
  priority := 204626
  description := "RUBI 4.1.12 #60"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:60" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#60"

/-- The heads `rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #63 -/
def rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting : CalculusRule where
  id := "integration.rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .or (.int (.var "m")) (.gt (.var "e") (.int 0))]
  priority := 204629
  description := "RUBI 4.1.12 #63"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:63" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#63"

/-- The heads `rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #64 -/
def rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting : CalculusRule where
  id := "integration.rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .or (.int (.var "m")) (.gt (.var "e") (.int 0))]
  priority := 204630
  description := "RUBI 4.1.12 #64"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:64" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#64"

/-- The heads `rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #65 -/
def rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion : CalculusRule where
  id := "integration.rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.var "x") (.var "n"))))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.var "d") (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.var "x") (.var "n")))))))]
  independent := ["e", "m", "c", "d", "n"]
  conditions := []
  priority := 204631
  description := "RUBI 4.1.12 #65"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:65" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#65"

/-- The heads `rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.1.12 #66 -/
def rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion : CalculusRule where
  id := "integration.rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.var "x") (.var "n"))))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .exp (.app2 .add (.app2 .mul (.var "c") (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.var "d") (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.var "x") (.var "n")))))))]
  independent := ["e", "m", "c", "d", "n"]
  conditions := []
  priority := 204632
  description := "RUBI 4.1.12 #66"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:66" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#66"

/-- The heads `rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.1.12 #67 -/
def rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 204633
  description := "RUBI 4.1.12 #67"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:67" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#67"

/-- The heads `rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.1.12 #68 -/
def rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 204634
  description := "RUBI 4.1.12 #68"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:68" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#68"

/-- The heads `rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
