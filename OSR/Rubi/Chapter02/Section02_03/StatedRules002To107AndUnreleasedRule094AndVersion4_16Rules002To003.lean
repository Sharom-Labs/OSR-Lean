module

public import OSR.Heads.Derivative
public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 2.3 Miscellaneous exponentials: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 2.3 #2 -/
def rubi02_03Rule002PolynomialTimesExpUnevaluated : CalculusRule where
  id := "integration.rubi02_03Rule002PolynomialTimesExpUnevaluated"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))]
  independent := ["F", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0)]
  priority := 203312
  description := "Rubi 4.17.3.0 2.3 #2"
  provenance := releaseProvenance "2 Exponentials/2.3 Miscellaneous exponentials.m#2"

/-- The heads `rubi02_03Rule002PolynomialTimesExpUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule002PolynomialTimesExpUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Rubi 4.17.3.0 2.3 #3 -/
def rubi02_03Rule003PolynomialTimesExpRewriting : CalculusRule where
  id := "integration.rubi02_03Rule003PolynomialTimesExpRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.fn "Px" (.args [(.var "x")]))))]
  independent := ["F", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203313
  description := "Rubi 4.17.3.0 2.3 #3"
  provenance := releaseProvenance "2 Exponentials/2.3 Miscellaneous exponentials.m#3"

/-- The heads `rubi02_03Rule003PolynomialTimesExpRewriting` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule003PolynomialTimesExpRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Rubi 4.17.3.0 2.3 #5 -/
def rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated : CalculusRule where
  id := "integration.rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))]
  independent := ["d", "e", "m", "F", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0)]
  priority := 203315
  description := "Rubi 4.17.3.0 2.3 #5"
  provenance := releaseProvenance "2 Exponentials/2.3 Miscellaneous exponentials.m#5"

/-- The heads `rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Rubi 4.17.3.0 2.3 #6 -/
def rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting : CalculusRule where
  id := "integration.rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")))))]
  independent := ["d", "e", "m", "F", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203316
  description := "Rubi 4.17.3.0 2.3 #6"
  provenance := releaseProvenance "2 Exponentials/2.3 Miscellaneous exponentials.m#6"

/-- The heads `rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 2.3 #91 -/
def rubi02_03Rule013ExpOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi02_03Rule013ExpOfBinomialInLinearSubstitution"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:91"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n"))))))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["F", "a", "b", "c", "d", "n"]
  conditions := [.int (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))),
    .nint (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203323
  description := "RUBI 2.3 #91"
  provenance := migratedListProvenance "rubi:2 Exponentials/2.3 Miscellaneous exponentials:91" "2 Exponentials/2.3 Miscellaneous exponentials.m#91"

/-- The heads `rubi02_03Rule013ExpOfBinomialInLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule013ExpOfBinomialInLinearSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 2.3 #17 -/
def rubi02_03Rule019LinearPowerTimesExpOfBinomialInLinearReduction : CalculusRule where
  id := "integration.rubi02_03Rule019LinearPowerTimesExpOfBinomialInLinearReduction"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["c", "d", "m", "F", "a", "b", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203329
  description := "RUBI 2.3 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:17" "2 Exponentials/2.3 Miscellaneous exponentials.m#17"

/-- The heads `rubi02_03Rule019LinearPowerTimesExpOfBinomialInLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule019LinearPowerTimesExpOfBinomialInLinearReduction.heads : List HeadSemantics := []

/-- RUBI 2.3 #19 -/
def rubi02_03Rule021LinearPowerTimesExpOfBinomialInLinearReduction : CalculusRule where
  id := "integration.rubi02_03Rule021LinearPowerTimesExpOfBinomialInLinearReduction"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .ln (.var "F"))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.var "n"))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["c", "d", "m", "F", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int (-1)),
    .defined (.app1 .ln (.var "F"))]
  priority := 203331
  description := "RUBI 2.3 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:19" "2 Exponentials/2.3 Miscellaneous exponentials.m#19"

/-- The heads `rubi02_03Rule021LinearPowerTimesExpOfBinomialInLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule021LinearPowerTimesExpOfBinomialInLinearReduction.heads : List HeadSemantics := []

/-- RUBI 2.3 #29 -/
def rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting : CalculusRule where
  id := "integration.rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))) (.fn "u" (.args [(.var "x")]))))]
  independent := ["F", "a", "b", "c", "d", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203343
  description := "RUBI 2.3 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:29" "2 Exponentials/2.3 Miscellaneous exponentials.m#29"

/-- The heads `rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Rubi 4.17.3.0 2.3 #34 -/
def rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated : CalculusRule where
  id := "integration.rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))))))]
  independent := ["F", "a", "b", "v0", "v1", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0)]
  priority := 203344
  description := "Rubi 4.17.3.0 2.3 #34"
  provenance := releaseProvenance "2 Exponentials/2.3 Miscellaneous exponentials.m#34"

/-- The heads `rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Rubi 4.17.3.0 2.3 #52 -/
def rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts : CalculusRule where
  id := "integration.rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:52"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.var "x") (.var "m")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["m", "F", "e", "c", "d", "a", "b", "p"]
  conditions := [.pred ⟨"osr1", "identity"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]) (.args []),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203362
  description := "Rubi 4.17.3.0 2.3 #52"
  provenance := releaseProvenance "2 Exponentials/2.3 Miscellaneous exponentials.m#52"

/-- The heads `rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule052XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads : List HeadSemantics := [Heads.identicallyEqual]

/-- RUBI 2.3 #98 -/
def rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution : CalculusRule where
  id := "integration.rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:98"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))])) (.pow (.var "G") (.app2 .add (.app2 .mul (.var "f") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g")) (.var "h")) (.pow (.var "d") (.int (-1))))))) (.pow (.var "H") (.app2 .add (.app2 .mul (.var "r") (.var "t")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "s")) (.var "t")) (.pow (.var "d") (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Numerator"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))]))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))])) (.int (-1))))))]
  independent := ["G", "h", "f", "g", "H", "t", "r", "s", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.rat (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "t") (.int 0),
    .ne (.var "s") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "G") (.int 1),
    .ne (.var "H") (.int 1),
    .ne (.var "F") (.int 1)]
  priority := 203372
  description := "RUBI 2.3 #98"
  provenance := migratedListProvenance "rubi:2 Exponentials/2.3 Miscellaneous exponentials:98" "2 Exponentials/2.3 Miscellaneous exponentials.m#98"

/-- The heads `rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator, OSR.Heads.numerator]

/-- RUBI 2.3 #102 -/
def rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts : CalculusRule where
  id := "integration.rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:102"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.var "x") (.var "m")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["m", "a", "F", "c", "d", "b"]
  conditions := [.pred ⟨"osr1", "identity"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .mul (.int (-1)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]) (.args []),
    .gt (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203383
  description := "RUBI 2.3 #102"
  provenance := migratedListProvenance "rubi:2 Exponentials/2.3 Miscellaneous exponentials:102" "2 Exponentials/2.3 Miscellaneous exponentials.m#102"

/-- The heads `rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts.heads : List HeadSemantics := [Heads.identicallyEqual]

/-- RUBI 2.3 #64 -/
def rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting : CalculusRule where
  id := "integration.rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "F", "g", "d", "e", "n", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .int (.var "m"),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203387
  description := "RUBI 2.3 #64"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:64" "2 Exponentials/2.3 Miscellaneous exponentials.m#64"

/-- The heads `rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 2.3 #65 -/
def rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["m", "F", "g", "d", "e", "n", "a", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .int (.var "m"),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203388
  description := "RUBI 2.3 #65"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:65" "2 Exponentials/2.3 Miscellaneous exponentials.m#65"

/-- The heads `rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 2.3 #106 -/
def rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:106"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))) (.fn "w" (.args [(.var "x")])))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []))])) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.var "F")) (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.var "F")) (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))))]) (.args []))])) (.int (-1)))) (.pow (.var "F") (.fn "u" (.args [(.var "x")])))) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1))))
  independent := ["F", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.var "F")) (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))))]) (.args [])),
    .pred ⟨"osr1", "identity"⟩ "x" (.args [(.app2 .mul (.fn "w" (.args [(.var "x")])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.var "F")) (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.var "F")) (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))))]) (.args []))]))), (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.var "F")) (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []))])))]) (.args [])]
  priority := 203414
  description := "RUBI 2.3 #106"
  provenance := migratedListProvenance "rubi:2 Exponentials/2.3 Miscellaneous exponentials:106" "2 Exponentials/2.3 Miscellaneous exponentials.m#106"

/-- The heads `rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule107ExpOfPolynomialTimesPolynomialPowerTimesPolynomialClosedForm.heads : List HeadSemantics := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.identicallyEqual, OSR.Heads.derivative]

/-- RUBI 2.3 #2 -/
def rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated : CalculusRule where
  id := "integration.rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))]
  independent := ["F", "c", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0)]
  priority := 203420
  description := "RUBI 2.3 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:2" "2 Exponentials/2.3 Miscellaneous exponentials.m#2"

/-- The heads `rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 2.3 #3 -/
def rubi02_03Version4_16Rule003PolynomialTimesExpRewriting : CalculusRule where
  id := "integration.rubi02_03Version4_16Rule003PolynomialTimesExpRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.fn "u" (.args [(.var "x")]))))]
  independent := ["F", "c", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "v1") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203421
  description := "RUBI 2.3 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:3" "2 Exponentials/2.3 Miscellaneous exponentials.m#3"

/-- The heads `rubi02_03Version4_16Rule003PolynomialTimesExpRewriting` uses, with their registered meanings. -/
noncomputable def rubi02_03Version4_16Rule003PolynomialTimesExpRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 2.3 #94 -/
def rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts : CalculusRule where
  id := "integration.rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:94"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.var "x") (.var "m")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["m", "F", "e", "c", "d", "a", "b", "p"]
  conditions := [.pred ⟨"osr1", "identity"⟩ "x" (.args [(.fn "v" (.args [(.var "x")])), (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]) (.args []),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203430
  description := "RUBI 2.3 #94"
  provenance := migratedListProvenance "rubi:2 Exponentials/2.3 Miscellaneous exponentials:94" "2 Exponentials/2.3 Miscellaneous exponentials.m#94"

/-- The heads `rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi02_03UnreleasedRule094XPowerTimesExpTimesPowerOfLinearInExpOfFunctionByParts.heads : List HeadSemantics := [Heads.identicallyEqual]

end

end OSR.Rubi
