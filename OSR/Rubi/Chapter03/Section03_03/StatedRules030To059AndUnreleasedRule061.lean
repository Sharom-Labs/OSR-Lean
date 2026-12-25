module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.3 u (a+b log(c (d+e x)^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.3 #57 -/
def rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting : CalculusRule where
  id := "integration.rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.int (.var "p"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203644
  description := "RUBI 3.3 #57"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:57" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#57"

/-- The heads `rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 3.3 #58 -/
def rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated : CalculusRule where
  id := "integration.rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.int (.var "p"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203645
  description := "RUBI 3.3 #58"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:58" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#58"

/-- The heads `rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 3.3 #43 -/
def rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansion : CalculusRule where
  id := "integration.rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansion"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m"))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "m") (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "m") (.app1 .ln (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m"))))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x")))) (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "d", "e", "n", "h", "i", "j", "m"]
  conditions := [.ne (.var "j") (.int 0),
    .ne (.var "m") (.int 0)]
  offCutComplex := [(.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))), (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))]
  priority := 203666
  description := "RUBI 3.3 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:43" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#43"

/-- The heads `rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansion` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansion.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 3.3 #59 -/
def rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts : CalculusRule where
  id := "integration.rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:59"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.fn "F" (.args [(.app2 .mul (.var "f") (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.fn "F" (.args [(.app2 .mul (.var "f") (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))])))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["f", "g", "h", "a", "b", "c", "d", "e", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203672
  description := "Rubi 4.17.3.0 3.3 #59"
  provenance := releaseProvenance "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#59"

/-- The heads `rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 3.3 #61 -/
def rubi03_03UnreleasedRule061PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts : CalculusRule where
  id := "integration.rubi03_03UnreleasedRule061PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:61"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.fn "F" (.args [(.app2 .mul (.var "f") (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.fn "F" (.args [(.app2 .mul (.var "f") (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))])))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["f", "g", "h", "a", "b", "c", "d", "e", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203679
  description := "RUBI 3.3 #61"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:61" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#61"

/-- The heads `rubi03_03UnreleasedRule061PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_03UnreleasedRule061PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts.heads : List HeadSemantics := [Heads.isPolynomial]

end

end OSR.Rubi
