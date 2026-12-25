module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.1.5 u (a+b log(c x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 3.1.5 #3 -/
def rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:3"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "r", "q", "c", "n"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .int (.var "m"),
    .or (.ne (.var "q") (.int 1)) (.ne (.var "m") (.int (-1))),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203506
  description := "Rubi 4.17.3.0 3.1.5 #3"
  provenance := releaseProvenance "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#3"

/-- The heads `rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #43 -/
def rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:43"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.var "I1") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "r", "q", "a", "b", "c", "n"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .int (.var "m"),
    .or (.ne (.var "q") (.int 1)) (.ne (.var "m") (.int (-1))),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203507
  description := "RUBI 3.1.5 #43"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:43" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#43"

/-- The heads `rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #21 -/
def rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluated : CalculusRule where
  id := "integration.rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluated"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Polyx" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Polyx" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Polyx" (.args [(.var "x")]))]) (.args [])]
  priority := 203509
  description := "RUBI 3.1.5 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:21" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#21"

/-- The heads `rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 3.1.5 #22 -/
def rubi03_01_05Rule031FunctionTimesPowerOfLinearInLogOfXPowerUnevaluated : CalculusRule where
  id := "integration.rubi03_01_05Rule031FunctionTimesPowerOfLinearInLogOfXPowerUnevaluated"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "AFx" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "AFx" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 203512
  description := "RUBI 3.1.5 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:22" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#22"

/-- The heads `rubi03_01_05Rule031FunctionTimesPowerOfLinearInLogOfXPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule031FunctionTimesPowerOfLinearInLogOfXPowerUnevaluated.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 3.1.5 #33 -/
def rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:33"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.var "I2"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "n", "p", "d", "e", "f", "r"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "r") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))), (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))]
  priority := 203514
  description := "Rubi 4.17.3.0 3.1.5 #33"
  provenance := releaseProvenance "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#33"

/-- The heads `rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 3.1.5 #38 -/
def rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:38"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["g", "m", "a", "b", "c", "n", "p", "d", "e", "f", "r"]
  conditions := [.or (.or (.ne (.var "p") (.int 1)) (.ne (.var "a") (.int 0))) (.eq (.var "d") (.int 0)),
    .ne (.var "g") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "r") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))), (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))]
  priority := 203519
  description := "Rubi 4.17.3.0 3.1.5 #38"
  provenance := releaseProvenance "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#38"

/-- The heads `rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 3.1.5 #42 -/
def rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:42"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.var "I2"))))
  integrals := [("I1", (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "f", "m", "r", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .rat (.var "m"),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.var "r") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.var "m") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.var "r") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.var "m") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.int 1) (.pow (.var "m") (.int (-1)))))) (.eq (.var "r") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.int 1) (.pow (.var "m") (.int (-1)))))) (.eq (.var "m") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.int 1) (.pow (.var "m") (.int (-1)))))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203523
  description := "Rubi 4.17.3.0 3.1.5 #42"
  provenance := releaseProvenance "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#42"

/-- The heads `rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 3.1.5 #43 -/
def rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:43"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.var "r")) (.var "I2"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "f", "m", "r", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203524
  description := "Rubi 4.17.3.0 3.1.5 #43"
  provenance := releaseProvenance "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#43"

/-- The heads `rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 3.1.5 #48 -/
def rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:48"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["g", "q", "d", "e", "f", "m", "r", "a", "b", "c", "n"]
  conditions := [.or (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))) (.rat (.var "m")),
    .or (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))) (.rat (.var "q")),
    .ne (.var "q") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203529
  description := "Rubi 4.17.3.0 3.1.5 #48"
  provenance := releaseProvenance "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#48"

/-- The heads `rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 3.1.5 #49 -/
def rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:49"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["g", "q", "d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .rat (.var "m"),
    .rat (.var "q"),
    .ne (.var "q") (.int (-1)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.int (.var "q")),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.gt (.var "q") (.int 0)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.int (.var "q")),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.gt (.var "q") (.int 0)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.int (.var "q")),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.gt (.var "q") (.int 0)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203530
  description := "Rubi 4.17.3.0 3.1.5 #49"
  provenance := releaseProvenance "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#49"

/-- The heads `rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 3.1.5 #50 -/
def rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:50"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.var "r")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int (-1)))) (.var "I1")))]
  independent := ["g", "q", "d", "e", "f", "m", "r", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .rat (.var "m"),
    .rat (.var "q"),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203531
  description := "Rubi 4.17.3.0 3.1.5 #50"
  provenance := releaseProvenance "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#50"

/-- The heads `rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #42 -/
def rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:42"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "r", "q", "c", "n"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .int (.var "m"),
    .or (.ne (.var "q") (.int 1)) (.ne (.var "m") (.int (-1))),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203542
  description := "RUBI 3.1.5 #42"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:42" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#42"

/-- The heads `rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #50 -/
def rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:50"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "n", "p", "d", "e", "f", "r"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "r") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))), (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))]
  priority := 203543
  description := "RUBI 3.1.5 #50"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:50" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#50"

/-- The heads `rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #51 -/
def rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:51"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["g", "m", "a", "b", "c", "n", "p", "d", "e", "f", "r"]
  conditions := [.or (.or (.ne (.var "p") (.int 1)) (.ne (.var "a") (.int 0))) (.eq (.var "d") (.int 0)),
    .ne (.var "g") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "r") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))), (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))]
  priority := 203544
  description := "RUBI 3.1.5 #51"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:51" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#51"

/-- The heads `rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #53 -/
def rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:53"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.var "I2")))
  integrals := [("I1", (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "f", "m", "r", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .rat (.var "m"),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.var "r") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.var "m") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.var "r") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.var "m") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.int 1) (.pow (.var "m") (.int (-1)))))) (.eq (.var "r") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.int 1) (.pow (.var "m") (.int (-1)))))) (.eq (.var "m") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.int 1) (.pow (.var "m") (.int (-1)))))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203545
  description := "RUBI 3.1.5 #53"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:53" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#53"

/-- The heads `rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #54 -/
def rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:54"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.var "r")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "f", "m", "r", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203546
  description := "RUBI 3.1.5 #54"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:54" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#54"

/-- The heads `rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #55 -/
def rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:55"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["g", "q", "d", "e", "f", "m", "r", "a", "b", "c", "n"]
  conditions := [.or (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))) (.rat (.var "m")),
    .or (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))) (.rat (.var "q")),
    .ne (.var "q") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203547
  description := "RUBI 3.1.5 #55"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:55" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#55"

/-- The heads `rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #56 -/
def rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:56"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["g", "q", "d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .rat (.var "m"),
    .rat (.var "q"),
    .ne (.var "q") (.int (-1)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.int (.var "q")),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.gt (.var "q") (.int 0)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.int (.var "q")),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.gt (.var "q") (.int 0)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.int (.var "q")),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.gt (.var "q") (.int 0)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203548
  description := "RUBI 3.1.5 #56"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:56" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#56"

/-- The heads `rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #57 -/
def rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts : CalculusRule where
  id := "integration.rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:57"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.var "r")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int (-1)))) (.var "I1")))]
  independent := ["g", "q", "d", "e", "f", "m", "r", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .rat (.var "m"),
    .rat (.var "q"),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203549
  description := "RUBI 3.1.5 #57"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:57" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#57"

/-- The heads `rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads : List HeadSemantics := []

end

end OSR.Rubi
