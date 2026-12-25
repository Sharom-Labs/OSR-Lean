module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.1: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m:2"
  x := "x"
  shape := .antideriv
  body := .app2 .mul (.int (1)) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))) (.int (-1)))
  result := .app2 .mul (.var "x") (.pow (.app2 .mul (.var "a") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int 2))) (.int (-1)))
  integrals := []
  conditions := []
  independent := ["a", "b"]
  priority := 208
  description := "Integrate a quadratic power or reduce it to the printed residual using its source coefficient and exponent constraints."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi01_01_02_01Rule005QuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_01Rule005QuadraticBinomialPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m:5"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "p")) (.pow (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))))]
  conditions := [.gt (.var "p") (.int (0)), .or (.int (.app2 .mul (.int (4)) (.var "p"))) (.int (.app2 .mul (.int (6)) (.var "p")))]
  independent := ["a", "b", "p"]
  priority := 211
  description := "Shift the quadratic exponent by one in a single residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_01_02_01Rule009QuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_01Rule009QuadraticBinomialPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m:9"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1)))))]
  conditions := [.gt (.int (-1)) (.var "p"), .or (.int (.app2 .mul (.int (4)) (.var "p"))) (.int (.app2 .mul (.int (6)) (.var "p"))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "p"]
  priority := 215
  description := "Shift the quadratic exponent by one in a single residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rubi01_01_02_01Rule003QuadraticBinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_01_02_01Rule003QuadraticBinomialPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m:3"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1)))))]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))), .gt (.int (0)) (.app2 .add (.var "p") (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1)))))]
  independent := ["a", "b", "p"]
  priority := 209
  description := "Shift the quadratic exponent by one in a single residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.3.1 #21 -/
def rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01 : CalculusRule where
  id := "integration.rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 19652
  description := "RUBI 1.1.3.1 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:21" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#21"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.1 #5 -/
def rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))]
  independent := ["a", "b", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 200391
  description := "RUBI 1.1.2.1 #5"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:5" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#5"

/-- RUBI 1.1.3.1 #9 -/
def rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.defined (.app1 .ln (.var "a")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))]
  priority := 200394
  description := "RUBI 1.1.3.1 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:9" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#9"

/-- The heads `rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.3.1 #10 -/
def rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution : CalculusRule where
  id := "integration.rubi01_01_02_01Rule008OneOverFractionalPowerOfQuadraticBinomialSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 7) (.pow (.int 6) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200395
  description := "RUBI 1.1.3.1 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:10" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#10"

/-- RUBI 1.1.3.1 #13 -/
def rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.app2 .root (.var "b") (.int 2))) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "x")) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))))
  independent := ["a", "b"]
  conditions := [.gt (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0),
    .or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200397
  description := "RUBI 1.1.3.1 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:13" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#13"

/-- RUBI 1.1.3.1 #14 -/
def rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "b")) (.int 2))) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "b")) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))))
  independent := ["a", "b"]
  conditions := [.gt (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0),
    .or (.gt (.int 0) (.var "a")) (.gt (.int 0) (.var "b")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200398
  description := "RUBI 1.1.3.1 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:14" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#14"

/-- RUBI 1.1.3.1 #15 -/
def rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 2)) (.pow (.var "a") (.int (-1)))) (.app1 .arctan (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 2)) (.int (-1))))))
  independent := ["a", "b"]
  conditions := [.gt (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200399
  description := "RUBI 1.1.3.1 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:15" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#15"

/-- RUBI 1.1.3.1 #16 -/
def rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "b")) (.int 2))) (.int (-1)))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "b")) (.int 2)) (.var "x")) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))))
  independent := ["a", "b"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))),
    .or (.gt (.var "a") (.int 0)) (.gt (.int 0) (.var "b")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200400
  description := "RUBI 1.1.3.1 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:16" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#16"

/-- RUBI 1.1.3.1 #17 -/
def rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.app2 .root (.var "b") (.int 2))) (.int (-1)))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))))
  independent := ["a", "b"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))),
    .or (.gt (.int 0) (.var "a")) (.gt (.var "b") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200401
  description := "RUBI 1.1.3.1 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:17" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#17"

/-- RUBI 1.1.3.1 #18 -/
def rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.pow (.var "a") (.int (-1)))) (.app1 .arctanh (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.int (-1))))))
  independent := ["a", "b"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200402
  description := "RUBI 1.1.3.1 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:18" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#18"

/-- RUBI 1.1.3.1 #19 -/
def rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app1 .arcsinh (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "x")) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.pow (.app2 .root (.var "b") (.int 2)) (.int (-1))))
  independent := ["a", "b"]
  conditions := [.gt (.var "a") (.int 0),
    .gt (.var "b") (.int 0)]
  priority := 200403
  description := "RUBI 1.1.3.1 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:19" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#19"

/-- RUBI 1.1.3.1 #20 -/
def rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "b")) (.int 2)) (.var "x")) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "b")) (.int 2)) (.int (-1))))
  independent := ["a", "b"]
  conditions := [.gt (.var "a") (.int 0),
    .gt (.int 0) (.var "b")]
  priority := 200404
  description := "RUBI 1.1.3.1 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:20" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#20"

/-- RUBI 1.1.3.1 #25 -/
def rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := []
  priority := 200406
  description := "RUBI 1.1.3.1 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:25" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#25"

/-- RUBI 1.1.3.1 #27 -/
def rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting : CalculusRule where
  id := "integration.rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.defined (.app1 .ln (.var "a")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))]
  priority := 200408
  description := "RUBI 1.1.3.1 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:27" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#27"

/-- The heads `rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.3.1 #28 -/
def rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution : CalculusRule where
  id := "integration.rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "b") (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 4))) (.pow (.var "a") (.int (-1))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))))]
  independent := ["a", "b"]
  conditions := [.gt (.int 0) (.var "a"),
    .ne (.var "b") (.int 0)]
  priority := 200409
  description := "RUBI 1.1.3.1 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:28" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#28"

/-- RUBI 1.1.3.1 #31 -/
def rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting : CalculusRule where
  id := "integration.rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.defined (.app1 .ln (.var "a")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))]
  priority := 200412
  description := "RUBI 1.1.3.1 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:31" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#31"

/-- The heads `rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.3.1 #32 -/
def rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitution : CalculusRule where
  id := "integration.rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.var "b") (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 4))) (.pow (.var "a") (.int (-1))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))))]
  independent := ["a", "b"]
  conditions := [.gt (.int 0) (.var "a"),
    .ne (.var "b") (.int 0)]
  priority := 200413
  description := "RUBI 1.1.3.1 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:32" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#32"

/-- RUBI 1.1.3.1 #33 -/
def rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitution : CalculusRule where
  id := "integration.rubi01_01_02_01Rule027OneOverCubeRootOfQuadraticBinomialSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:33"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "x") (.int 3))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200414
  description := "RUBI 1.1.3.1 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:33" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#33"

/-- RUBI 1.1.3.1 #34 -/
def rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitution : CalculusRule where
  id := "integration.rubi01_01_02_01Rule028OneOverQuadraticBinomialToTwoThirdsSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:34"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "x")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "x") (.int 3))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200415
  description := "RUBI 1.1.3.1 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:34" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#34"

/-- RUBI 1.1.3.1 #36 -/
def rubi01_01_02_01Rule029OneOverSixthRootOfQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi01_01_02_01Rule029OneOverSixthRootOfQuadraticBinomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 6) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.var "x")) (.pow (.app2 .mul (.int 2) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 6) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 7) (.pow (.int 6) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b"]
  priority := 200416
  description := "RUBI 1.1.3.1 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:36" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#36"

/-- RUBI 1.1.2.1 #31 -/
def rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitution : CalculusRule where
  id := "integration.rubi01_01_02_01Rule030OneOverFractionalPowerOfQuadraticBinomialSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 5) (.pow (.int 6) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200417
  description := "RUBI 1.1.2.1 #31"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:31" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#31"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.1 #44 -/
def rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:44"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "v1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["a", "b", "v0", "v1", "n", "p"]
  conditions := [.or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 1)),
    .ne (.var "v1") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200420
  description := "RUBI 1.1.3.1 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:44" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#44"

end

end OSR.Rubi
