module

public import OSR.Heads.EllipticE
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.2.1 (a+b x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.1 #8 -/
def rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1))))) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")))), (.int 2)])))
  independent := ["a", "b"]
  conditions := [.gt (.var "a") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200393
  description := "RUBI 1.1.3.1 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:8" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#8"

/-- The heads `rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.1.3.1 #26 -/
def rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:26"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")))), (.int 2)])))
  independent := ["a", "b"]
  conditions := [.gt (.var "a") (.int 0),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200407
  description := "RUBI 1.1.3.1 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:26" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#26"

/-- The heads `rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticE]

/-- RUBI 1.1.3.1 #29 -/
def rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:29"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")))), (.int 2)])))
  independent := ["a", "b"]
  conditions := [.gt (.var "a") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200410
  description := "RUBI 1.1.3.1 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:29" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#29"

/-- The heads `rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.3.1 #30 -/
def rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:30"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")))), (.int 2)])))
  independent := ["a", "b"]
  conditions := [.gt (.var "a") (.int 0),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200411
  description := "RUBI 1.1.3.1 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:30" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#30"

/-- The heads `rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

end

end OSR.Rubi
