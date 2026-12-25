module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section

/-! # Rubi section 1.1.1.2: a locally constant factor taken out of the integral (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.1.2 #9 -/
def rubi01_01_01_02Rule012TwoLinearPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_01_02Rule012TwoLinearPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))) (.var "m")))]
  independent := ["a", "b", "m", "c", "d"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "d")) (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2))))]
  priority := 200050
  description := "RUBI 1.1.1.2 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:9" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#9"

/-- The heads `rubi01_01_01_02Rule012TwoLinearPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_02Rule012TwoLinearPowersRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 1.1.1.2 #3 -/
def rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.var "n")))))]
  independent := ["u", "a", "b", "m", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .or (.int (.var "m")) (.defined (.app1 .ln (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))))),
    .ne (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0)]
  offCutComplex := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  priority := 200041
  description := "Rubi 4.17.3.0 1.1.1.2 #3"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#3"

noncomputable def rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.1.2 #24 -/
def rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))) (.var "m")))]
  independent := ["a", "b", "m", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2))))]
  priority := 200100
  description := "RUBI 1.1.1.2 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:24" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#24"

/-- The heads `rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_02Version4_16Rule024TwoLinearPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.1.2 #25 -/
def rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))) (.var "m")))]
  independent := ["a", "b", "m", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2))))]
  priority := 200101
  description := "RUBI 1.1.1.2 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:25" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#25"

/-- The heads `rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_02Version4_16Rule025TwoLinearPowersRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
