module

public import OSR.Heads.EllipticF
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.1 (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.1 #59 -/
def rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:59"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))])))
  independent := ["a", "b"]
  conditions := [.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200985
  description := "RUBI 1.1.3.1 #59"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:59" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#59"

/-- The heads `rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- Rubi 4.17.3.0 1.1.3.1 #24 -/
def rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x"))), (.int (-1))])))
  independent := ["a", "b"]
  conditions := [.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0),
    .gt (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200986
  description := "Rubi 4.17.3.0 1.1.3.1 #24"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#24"

/-- The heads `rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.3.1 #60 -/
def rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:60"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2))) (.int (-1)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))])))
  independent := ["a", "b"]
  conditions := [.gt (.int 0) (.var "a"),
    .gt (.var "b") (.int 0),
    .int (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2))]
  priority := 200987
  description := "RUBI 1.1.3.1 #60"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:60" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#60"

/-- The heads `rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.3.1 #61 -/
def rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:61"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2))) (.app2 .root (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2))) (.int (-1)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))])))
  independent := ["a", "b"]
  conditions := [.gt (.int 0) (.var "a"),
    .gt (.var "b") (.int 0)]
  priority := 200988
  description := "RUBI 1.1.3.1 #61"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:61" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#61"

/-- The heads `rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.3.1 #22 -/
def rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:22"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "b")) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.pow (.var "a") (.pow (.int 4) (.int (-1)))) (.int (-1))))), (.int (-1))])) (.pow (.app2 .mul (.pow (.var "a") (.pow (.int 4) (.int (-1)))) (.pow (.app2 .mul (.int (-1)) (.var "b")) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  independent := ["a", "b"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))),
    .gt (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201020
  description := "RUBI 1.1.3.1 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:22" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#22"

/-- The heads `rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

end

end OSR.Rubi
