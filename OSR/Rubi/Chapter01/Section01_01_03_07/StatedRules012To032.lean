module

public import OSR.Heads.EllipticE
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.7 P(x) (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.7 #21 -/
def rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .add (.app2 .mul (.var "B") (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.fn "s" (.args [(.var "a"), (.var "b")]))))) (.pow (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .add (.app2 .mul (.var "B") (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.fn "s" (.args [(.var "a"), (.var "b")]))))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .add (.app2 .mul (.var "B") (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.fn "s" (.args [(.var "a"), (.var "b")]))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b")]))) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["A", "B", "a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 3))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 3))),
    .ne (.var "a") (.int 0)]
  priority := 201341
  description := "RUBI 1.1.3.7 #21"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:21" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#21"

/-- The heads `rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.7 #22 -/
def rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .add (.app2 .mul (.var "B") (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.var "A") (.fn "s" (.args [(.var "a"), (.var "b")]))))) (.pow (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b")]))) (.pow (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .add (.app2 .mul (.var "B") (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "A")) (.fn "s" (.args [(.var "a"), (.var "b")]))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.app2 .add (.app2 .mul (.var "B") (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.var "A") (.fn "s" (.args [(.var "a"), (.var "b")]))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2)) (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["A", "B", "a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 3))),
    .ne (.var "a") (.int 0)]
  priority := 201342
  description := "RUBI 1.1.3.7 #22"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:22" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#22"

/-- The heads `rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.7 #38 -/
def rubi01_01_03_07Rule029LinearOverSqrtCubicBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_07Rule029LinearOverSqrtCubicBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:38"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 3))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2))) (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.app2 .root (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.int 2))) (.var "d")) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .add (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1)))))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.var "x"))) (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .add (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int (-1))))), (.app2 .add (.int (-7)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.app2 .root (.int 3) (.int 2))))]))))
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 0),
    .defined (.app1 .ln (.var "a")),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.int 5) (.app2 .mul (.int (-3)) (.app2 .root (.int 3) (.int 2))))) (.var "a")) (.pow (.var "d") (.int 3)))]
  offCutComplex := [(.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1)))))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.var "x"))) (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))), (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .add (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1))))]
  priority := 201358
  description := "RUBI 1.1.3.7 #38"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:38" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#38"

/-- The heads `rubi01_01_03_07Rule029LinearOverSqrtCubicBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule029LinearOverSqrtCubicBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.1.3.7 #39 -/
def rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.fn "r" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2))))) (.var "d")) (.fn "s" (.args [(.var "b"), (.var "a")])))) (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.defined (.fn "s" (.args [(.var "b"), (.var "a")])),
    .ne (.fn "r" (.args [(.var "b"), (.var "a")])) (.int 0)]
  priority := 201359
  description := "RUBI 1.1.3.7 #39"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:39" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#39"

/-- The heads `rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule030LinearOverSqrtCubicBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.7 #40 -/
def rubi01_01_03_07Rule031LinearOverSqrtCubicBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_07Rule031LinearOverSqrtCubicBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:40"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 3))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2))) (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.app2 .root (.app2 .add (.int 2) (.app2 .root (.int 3) (.int 2))) (.int 2))) (.var "d")) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .add (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1)))))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.var "x"))) (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .add (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int (-1))))), (.app2 .add (.int (-7)) (.app2 .mul (.int 4) (.app2 .root (.int 3) (.int 2))))]))))
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 0),
    .defined (.app1 .ln (.app2 .mul (.int (-1)) (.var "a"))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.int 5) (.app2 .mul (.int 3) (.app2 .root (.int 3) (.int 2))))) (.var "a")) (.pow (.var "d") (.int 3)))]
  offCutComplex := [(.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1)))))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.var "x"))) (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .add (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1))))]
  priority := 201360
  description := "RUBI 1.1.3.7 #40"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:40" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#40"

/-- The heads `rubi01_01_03_07Rule031LinearOverSqrtCubicBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule031LinearOverSqrtCubicBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.1.3.7 #41 -/
def rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.fn "r" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.fn "s" (.args [(.var "b"), (.var "a")])))) (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.defined (.fn "s" (.args [(.var "b"), (.var "a")])),
    .ne (.fn "r" (.args [(.var "b"), (.var "a")])) (.int 0)]
  priority := 201361
  description := "RUBI 1.1.3.7 #41"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:41" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#41"

/-- The heads `rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion.heads : List HeadSemantics := []

end

end OSR.Rubi
