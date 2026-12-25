module

public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.1.12 (e x)^m (a+b sinh(c+d x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.1.12 #3 -/
def rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .int (.var "p"),
    .gt (.var "p") (.int 1)]
  priority := 206620
  description := "RUBI 6.1.12 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:3" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#3"

/-- The heads `rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #4 -/
def rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .int (.var "p"),
    .gt (.var "p") (.int 1)]
  priority := 206621
  description := "RUBI 6.1.12 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:4" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#4"

/-- The heads `rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #73 -/
def rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:73"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n")))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .int (.var "p"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206624
  description := "RUBI 6.1.12 #73"
  provenance := migratedListProvenance "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:73" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#73"

/-- The heads `rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 6.1.12 #74 -/
def rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:74"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n")))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .int (.var "p"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206625
  description := "RUBI 6.1.12 #74"
  provenance := migratedListProvenance "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:74" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#74"

/-- The heads `rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 6.1.12 #9 -/
def rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 206628
  description := "RUBI 6.1.12 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:9" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#9"

/-- The heads `rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #10 -/
def rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 206629
  description := "RUBI 6.1.12 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:10" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#10"

/-- The heads `rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #23 -/
def rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting : CalculusRule where
  id := "integration.rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206642
  description := "RUBI 6.1.12 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:23" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#23"

/-- The heads `rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #24 -/
def rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting : CalculusRule where
  id := "integration.rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206643
  description := "RUBI 6.1.12 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:24" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#24"

/-- The heads `rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #69 -/
def rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:69"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n")))) (.pow (.pow (.var "e") (.var "n")) (.int (-1)))))))) (.var "p"))))]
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
  priority := 206658
  description := "RUBI 6.1.12 #69"
  provenance := migratedListProvenance "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:69" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#69"

/-- The heads `rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 6.1.12 #70 -/
def rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:70"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n")))) (.pow (.pow (.var "e") (.var "n")) (.int (-1)))))))) (.var "p"))))]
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
  priority := 206659
  description := "RUBI 6.1.12 #70"
  provenance := migratedListProvenance "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:70" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#70"

/-- The heads `rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 6.1.12 #39 -/
def rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 206660
  description := "RUBI 6.1.12 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:39" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#39"

/-- The heads `rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #40 -/
def rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 206661
  description := "RUBI 6.1.12 #40"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:40" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#40"

/-- The heads `rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #71 -/
def rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:71"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .mul (.pow (.var "e") (.var "n")) (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n")))) (.int (-1)))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))) (.int (-1)))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .rat (.var "m")]
  priority := 206668
  description := "RUBI 6.1.12 #71"
  provenance := migratedListProvenance "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:71" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#71"

/-- The heads `rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule051XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 6.1.12 #72 -/
def rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:72"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .mul (.pow (.var "e") (.var "n")) (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n")))) (.int (-1)))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))) (.int (-1)))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .rat (.var "m")]
  priority := 206669
  description := "RUBI 6.1.12 #72"
  provenance := migratedListProvenance "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:72" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#72"

/-- The heads `rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule052XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 6.1.12 #47 -/
def rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:47"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.pow (.var "x") (.int (-1))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  offCutComplex := [(.var "x")]
  priority := 206670
  description := "RUBI 6.1.12 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:47" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#47"

/-- The heads `rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #47 for a positive `e`. -/
def rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:47"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.pow (.var "x") (.int (-1))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .nrat (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .gt (.var "e") (.int 0)]
  priority := 206670
  description := "RUBI 6.1.12 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:47" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#47"

/-- The heads `rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionNondegenerate.heads : List HeadSemantics := rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads

/-- RUBI 6.1.12 #48 -/
def rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:48"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.pow (.var "x") (.int (-1))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  offCutComplex := [(.var "x")]
  priority := 206671
  description := "RUBI 6.1.12 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:48" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#48"

/-- The heads `rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #48 for a positive `e`. -/
def rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:48"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.pow (.var "x") (.int (-1))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .nrat (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .gt (.var "e") (.int 0)]
  priority := 206671
  description := "RUBI 6.1.12 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:48" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#48"

/-- The heads `rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionNondegenerate.heads : List HeadSemantics := rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads

/-- RUBI 6.1.12 #75 -/
def rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:75"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n")))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206672
  description := "RUBI 6.1.12 #75"
  provenance := migratedListProvenance "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:75" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#75"

/-- The heads `rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 6.1.12 #76 -/
def rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution : CalculusRule where
  id := "integration.rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:76"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n")))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206673
  description := "RUBI 6.1.12 #76"
  provenance := migratedListProvenance "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:76" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#76"

/-- The heads `rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 6.1.12 #49 -/
def rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting : CalculusRule where
  id := "integration.rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .rat (.var "n"),
    .nint (.var "n"),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206674
  description := "RUBI 6.1.12 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:49" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#49"

/-- The heads `rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #50 -/
def rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting : CalculusRule where
  id := "integration.rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .rat (.var "n"),
    .nint (.var "n"),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206675
  description := "RUBI 6.1.12 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:50" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#50"

/-- The heads `rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #53 -/
def rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting : CalculusRule where
  id := "integration.rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .ne (.var "m") (.int (-1)),
    .int (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))),
    .gt (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.int 0),
    .nint (.var "n"),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206678
  description := "RUBI 6.1.12 #53"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:53" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#53"

/-- The heads `rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #54 -/
def rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting : CalculusRule where
  id := "integration.rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .ne (.var "m") (.int (-1)),
    .int (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))),
    .gt (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.int 0),
    .nint (.var "n"),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206679
  description := "RUBI 6.1.12 #54"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:54" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#54"

/-- The heads `rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #57 -/
def rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 206682
  description := "RUBI 6.1.12 #57"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:57" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#57"

/-- The heads `rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 6.1.12 #58 -/
def rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated : CalculusRule where
  id := "integration.rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 206683
  description := "RUBI 6.1.12 #58"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:58" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#58"

/-- The heads `rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
