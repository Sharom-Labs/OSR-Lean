module

public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.3 u (a+b log(c (d+e x)^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.3 #52 -/
def rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts : CalculusRule where
  id := "integration.rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:52"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "I1") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "f", "g"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203630
  description := "RUBI 3.3 #52"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:52" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#52"

/-- The heads `rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts.heads : List HeadSemantics := []

/-- RUBI 3.3 #53 -/
def rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts : CalculusRule where
  id := "integration.rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:53"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f1") (.app2 .mul (.var "g1") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "f2") (.app2 .mul (.var "g2") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "I1") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "f1") (.var "f2")) (.app2 .mul (.app2 .mul (.var "g1") (.var "g2")) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "f1", "g1", "f2", "g2"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "f2") (.var "g1")) (.app2 .mul (.var "f1") (.var "g2"))) (.int 0),
    .gt (.var "f1") (.int 0),
    .gt (.var "f2") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203631
  description := "RUBI 3.3 #53"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:53" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#53"

/-- The heads `rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts.heads : List HeadSemantics := []

/-- RUBI 3.3 #54 -/
def rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:54"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "r")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "r")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "r")])) (.var "r"))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "r")]))))) (.var "n")))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "r")])) (.int (-1))))))]
  independent := ["f", "g", "r", "q", "a", "b", "c", "d", "e", "n", "p"]
  conditions := [.rat (.var "r"),
    .nint (.var "r"),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203634
  description := "RUBI 3.3 #54"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:54" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#54"

/-- The heads `rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- Rubi 4.17.3.0 3.3 #26 -/
def rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts : CalculusRule where
  id := "integration.rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:26"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["m", "f", "g", "r", "q", "a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "m"),
    .int (.var "q"),
    .int (.var "r"),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203640
  description := "Rubi 4.17.3.0 3.3 #26"
  provenance := releaseProvenance "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#26"

/-- The heads `rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.heads : List HeadSemantics := []

/-- RUBI 3.3 #56 -/
def rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:56"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "r")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "r")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "r")])) (.var "r"))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "r")]))))) (.var "n")))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "r")])) (.int (-1))))))]
  independent := ["m", "f", "g", "r", "q", "a", "b", "c", "d", "e", "n", "p"]
  conditions := [.rat (.var "r"),
    .nint (.var "r"),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203641
  description := "RUBI 3.3 #56"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:56" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#56"

/-- The heads `rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 3.3 #24 -/
def rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluated : CalculusRule where
  id := "integration.rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluated"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Polyx" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Polyx" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Polyx" (.args [(.var "x")]))]) (.args [])]
  priority := 203643
  description := "RUBI 3.3 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:24" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#24"

/-- The heads `rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 3.3 #25 -/
def rubi03_03Rule032FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated : CalculusRule where
  id := "integration.rubi03_03Rule032FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "AFx" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "AFx" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  priority := 203646
  description := "RUBI 3.3 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:25" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#25"

/-- The heads `rubi03_03Rule032FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule032FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 3.3 #35 -/
def rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts : CalculusRule where
  id := "integration.rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:35"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["f", "m", "a", "b", "c", "d", "e", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203649
  description := "Rubi 4.17.3.0 3.3 #35"
  provenance := releaseProvenance "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#35"

/-- The heads `rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 3.3 #40 -/
def rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts : CalculusRule where
  id := "integration.rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:40"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["g", "q", "f", "m", "a", "b", "c", "d", "e", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203654
  description := "Rubi 4.17.3.0 3.3 #40"
  provenance := releaseProvenance "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#40"

/-- The heads `rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads : List HeadSemantics := []

/-- RUBI 3.3 #49 -/
def rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated : CalculusRule where
  id := "integration.rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "v0", "v1", "n", "p"]
  conditions := [.ne (.var "v1") (.int 0)]
  priority := 203673
  description := "RUBI 3.3 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:49" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#49"

/-- The heads `rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads : List HeadSemantics := []

/-- RUBI 3.3 #51 -/
def rubi03_03Rule062FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated : CalculusRule where
  id := "integration.rubi03_03Rule062FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "AFx" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "AFx" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  priority := 203675
  description := "RUBI 3.3 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:51" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#51"

/-- The heads `rubi03_03Rule062FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi03_03Rule062FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads : List HeadSemantics := []

/-- RUBI 3.3 #55 -/
def rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts : CalculusRule where
  id := "integration.rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:55"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["m", "f", "g", "r", "q", "a", "b", "c", "d", "e", "n"]
  conditions := [.int (.var "m"),
    .int (.var "q"),
    .int (.var "r"),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203676
  description := "RUBI 3.3 #55"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:55" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#55"

/-- The heads `rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.heads : List HeadSemantics := []

/-- RUBI 3.3 #59 -/
def rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts : CalculusRule where
  id := "integration.rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:59"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["f", "m", "a", "b", "c", "d", "e", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203677
  description := "RUBI 3.3 #59"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:59" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#59"

/-- The heads `rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads : List HeadSemantics := []

/-- RUBI 3.3 #60 -/
def rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts : CalculusRule where
  id := "integration.rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:60"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["g", "q", "f", "m", "a", "b", "c", "d", "e", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))), (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))]
  priority := 203678
  description := "RUBI 3.3 #60"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:60" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#60"

/-- The heads `rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads : List HeadSemantics := []

end

end OSR.Rubi
