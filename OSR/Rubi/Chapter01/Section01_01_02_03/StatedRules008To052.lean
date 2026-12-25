module

public import OSR.Heads.EllipticE
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.2.3 (a+b x^2)^p (c+d x^2)^q: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.3 #25 -/
def rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.var "d")) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.var "a") (.int 0),
    .ne (.app2 .root (.var "d") (.int 2)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.pow (.var "c") (.int (-1))))]
  priority := 200468
  description := "RUBI 1.1.2.3 #25"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:25" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#25"

/-- The heads `rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.2.3 #25 for `c > 0` over ℝ and `c ≠ 0` over ℂ. -/
def rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.var "d")) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.var "a") (.int 0),
    .ne (.app2 .root (.var "d") (.int 2)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .defined (.app1 .ln (.var "c"))]
  offCutComplex := [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.pow (.var "c") (.int (-1))))]
  priority := 200468
  description := "RUBI 1.1.2.3 #25"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:25" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#25"

/-- The heads `rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_02_03Rule008OneOverTwoSqrtsOfQuadraticBinomialClosedForm.heads

/-- RUBI 1.1.3.3 #33 -/
def rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:33"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200494
  description := "RUBI 1.1.3.3 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:33" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#33"

/-- The heads `rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.1.3.3 #40 -/
def rubi01_01_02_03Rule043OneOverTwoSqrtsOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_03Rule043OneOverTwoSqrtsOfQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:40"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .root (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .root (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.int 0),
    .defined (.app1 .ln (.var "a")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1)))), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.var "x") (.int 2))))]
  priority := 200501
  description := "RUBI 1.1.3.3 #40"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:40" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#40"

/-- The heads `rubi01_01_02_03Rule043OneOverTwoSqrtsOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_03Rule043OneOverTwoSqrtsOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.3.3 #41 -/
def rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:41"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.app2 .root (.var "c") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.int 0),
    .gt (.var "c") (.int 0),
    .gt (.var "a") (.int 0)]
  priority := 200502
  description := "RUBI 1.1.3.3 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:41" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#41"

/-- The heads `rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_03Rule045OneOverTwoSqrtsOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.3.3 #42 -/
def rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:42"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arccos (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))),
    .gt (.var "c") (.int 0),
    .gt (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (-1))))) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 200503
  description := "RUBI 1.1.3.3 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:42" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#42"

/-- The heads `rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.2.3 #61 -/
def rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:61"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-2)) (.var "a")) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.var "c")) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))]))))
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.int 0) (.var "a"),
    .gt (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200506
  description := "RUBI 1.1.2.3 #61"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:61" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#61"

/-- The heads `rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.1.3.3 #46 -/
def rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:46"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.int 0),
    .gt (.var "c") (.int 0),
    .gt (.var "a") (.int 0)]
  priority := 200508
  description := "RUBI 1.1.3.3 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:46" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#46"

/-- The heads `rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.1.3.3 #47 -/
def rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:47"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arccos (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))),
    .gt (.var "c") (.int 0),
    .gt (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (-1))))) (.int 0)]
  priority := 200509
  description := "RUBI 1.1.3.3 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:47" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#47"

/-- The heads `rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

end

end OSR.Rubi
