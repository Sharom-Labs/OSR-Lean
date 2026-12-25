module

public import OSR.Heads.EllipticE
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.2.3 #73 -/
def rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm : CalculusRule where
  id := "integration.rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:73"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.var "a") (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")))), (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))]))))
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .eq (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)))) (.int 0)]
  priority := 202315
  description := "RUBI 1.2.2.3 #73"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:73" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#73"

/-- The heads `rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.2.2.3 #75 -/
def rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm : CalculusRule where
  id := "integration.rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:75"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.app2 .root (.app2 .mul (.var "a") (.pow (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))]))))
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int 0) (.var "a"),
    .gt (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))))) (.int 0)]
  priority := 202317
  description := "RUBI 1.2.2.3 #75"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:75" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#75"

/-- The heads `rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.2.2.3 #76 -/
def rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:76"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.int 2) (.int 2))) (.var "e")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.var "c")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))]))))
  independent := ["d", "e", "a", "c"]
  conditions := [.gt (.int 0) (.var "a"),
    .gt (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)))) (.int 0),
    .int (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))]
  priority := 202318
  description := "RUBI 1.2.2.3 #76"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:76" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#76"

/-- The heads `rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.2.2.3 #77 -/
def rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:77"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.int 2) (.int 2))) (.var "e")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.app2 .root (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))]))))
  independent := ["d", "e", "a", "c"]
  conditions := [.gt (.int 0) (.var "a"),
    .gt (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)))) (.int 0)]
  priority := 202319
  description := "RUBI 1.2.2.3 #77"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:77" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#77"

/-- The heads `rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.2.2.3 #81 -/
def rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm : CalculusRule where
  id := "integration.rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:81"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))])))
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "a") (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.int 0)]
  priority := 202324
  description := "RUBI 1.2.2.3 #81"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:81" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#81"

/-- The heads `rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.2.2.3 #83 -/
def rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedForm : CalculusRule where
  id := "integration.rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:83"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1))))])))
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "a") (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))))) (.int 0)]
  priority := 202326
  description := "RUBI 1.2.2.3 #83"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:83" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#83"

/-- The heads `rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.2.2.3 #83 for `a > 0` and `c < 0`. -/
def rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:83"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1))))])))
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "a") (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.int 0) (.var "c")]
  priority := 202326
  description := "RUBI 1.2.2.3 #83"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:83" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#83"

/-- The heads `rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads

/-- RUBI 1.2.2.3 #85 -/
def rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm : CalculusRule where
  id := "integration.rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:85"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.var "a") (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")))), (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))]))))
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .eq (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)))) (.int 0)]
  priority := 202328
  description := "RUBI 1.2.2.3 #85"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:85" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#85"

/-- The heads `rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.2.2.3 #85 for `b² < 4 a c` or `b/a > 0`. -/
def rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:85"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.var "a") (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")))), (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))]))))
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .eq (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)))) (.int 0),
    .or (.gt (.int 0) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0))]
  priority := 202328
  description := "RUBI 1.2.2.3 #85"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:85" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#85"

/-- The heads `rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads

/-- RUBI 1.2.2.3 #86 -/
def rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:86"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.var "a") (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))]))))
  independent := ["d", "e", "a", "c"]
  conditions := [.gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .eq (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)))) (.int 0)]
  priority := 202329
  description := "RUBI 1.2.2.3 #86"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:86" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#86"

/-- The heads `rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.2.2.3 #100 -/
def rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm : CalculusRule where
  id := "integration.rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:100"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int 2))) (.app2 .root (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.int (-1))))])))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 202372
  description := "RUBI 1.2.2.3 #100"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:100" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#100"

/-- The heads `rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.2.2.3 #100 for `b² < 4 a c` or `b/a > 0`. -/
def rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:100"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int 2))) (.app2 .root (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.int (-1))))])))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .or (.gt (.int 0) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0))]
  priority := 202372
  description := "RUBI 1.2.2.3 #100"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:100" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#100"

/-- The heads `rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerate.heads : List HeadSemantics := rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm.heads

/-- RUBI 1.2.2.3 #45 -/
def rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm : CalculusRule where
  id := "integration.rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:45"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "a") (.int 2))) (.app2 .root (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "e")) (.int (-1))))])))
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202378
  description := "RUBI 1.2.2.3 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:45" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#45"

/-- The heads `rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.2.2.3 #45 for `e < 0` and `b d > 4 a e`. -/
def rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:45"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "a") (.int 2))) (.app2 .root (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "e")) (.int (-1))))])))
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.int 0) (.var "e"),
    .gt (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "e"))) (.int 0)]
  priority := 202378
  description := "RUBI 1.2.2.3 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:45" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#45"

/-- The heads `rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.heads

/-- RUBI 1.2.2.3 #49 -/
def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:49"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "e")) (.int (-1))))])))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 202382
  description := "RUBI 1.2.2.3 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:49" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#49"

/-- The heads `rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.2.2.3 #49 for `e < 0` and `b d > 4 a e`. -/
def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:49"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "e")) (.int (-1))))])))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .gt (.int 0) (.var "e"),
    .gt (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "e"))) (.int 0)]
  priority := 202382
  description := "RUBI 1.2.2.3 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:49" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#49"

/-- The heads `rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm.heads

end

end OSR.Rubi
