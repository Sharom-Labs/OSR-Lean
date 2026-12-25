module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

def rubi01_01_01_01Rule029TwoXPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule029TwoXPowersRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:29"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")) (.pow (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p")))))]
  conditions := []
  independent := ["a", "m", "n", "p"]
  offCutComplex := [(.var "x")]
  priority := 200022
  description := "Rubi 4.17.3.0 1.1.1.1 #29"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#29", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

noncomputable def rubi01_01_01_01Rule029TwoXPowersRewriting.heads : List HeadSemantics := []

def rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:38"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.var "p"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "k"))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.var "p")) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "k"))) (.var "r"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.app2 .mul (.var "n") (.var "q"))) (.app2 .mul (.var "k") (.var "r")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.app2 .mul (.var "n") (.var "q"))) (.app2 .mul (.var "k") (.var "r"))))))]
  conditions := []
  independent := ["a", "b", "c", "k", "m", "n", "p", "q", "r", "u"]
  offCutComplex := [(.var "x")]
  priority := 200031
  description := "Rubi 4.17.3.0 1.1.1.1 #38"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#38", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

noncomputable def rubi01_01_01_01Rule038FunctionTimesThreeXPowersRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 1.1.1.1 #39 -/
def rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.var "p"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.var "b") (.fn "k1" (.args [(.var "q")])))) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k1" (.args [(.var "q")])))))) (.pow (.pow (.var "x") (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.app2 .mul (.var "n") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k1" (.args [(.var "q")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.app2 .mul (.var "n") (.var "q"))))))]
  independent := ["a", "m", "p", "b", "n", "q"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .int (.fn "k1" (.args [(.var "q")]))]
  offCutComplex := [(.var "x")]
  priority := 200032
  description := "Rubi 4.17.3.0 1.1.1.1 #39"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#39"

/-- The heads `rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_01Rule039FunctionTimesTwoXPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 9.1 #14 -/
def rubi01_01_01_01Rule040FunctionTimesXPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule040FunctionTimesXPowerRewriting"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .mul (.var "n") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .mul (.var "m") (.var "n")))))]
  independent := ["a", "n", "m"]
  conditions := [.int (.fn "k" (.args [(.var "m")]))]
  offCutComplex := [(.var "x")]
  priority := 200033
  description := "RUBI 9.1 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:14" "9 Miscellaneous/9.1 Integrand simplification rules.m#14"

/-- The heads `rubi01_01_01_01Rule040FunctionTimesXPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.heads : List HeadSemantics := []

def rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:34"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))) (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "k"))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))) (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "k"))) (.var "r"))) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.var "j") (.var "q"))) (.app2 .mul (.var "k") (.var "r")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "i") (.var "p"))) (.app2 .mul (.var "j") (.var "q"))) (.app2 .mul (.var "k") (.var "r"))))))]
  conditions := []
  independent := ["a", "b", "c", "d", "i", "j", "k", "m", "p", "q", "r", "u"]
  offCutComplex := [(.app2 .mul (.var "a") (.var "x"))]
  priority := 28
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

noncomputable def rubi01_01_01_01Rule034FunctionTimesFourXPowersRewriting.heads : List HeadSemantics := []

def rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:35"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.var "j") (.var "q")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "i") (.var "p"))) (.app2 .mul (.var "j") (.var "q"))))))]
  conditions := []
  independent := ["a", "b", "c", "i", "j", "m", "p", "q", "u"]
  offCutComplex := [(.app2 .mul (.var "a") (.var "x"))]
  priority := 200028
  description := "Rubi 4.17.3.0 1.1.1.1 #35"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#35", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

noncomputable def rubi01_01_01_01Rule035FunctionTimesThreeXPowersRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 1.1.1.1 #36 -/
def rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.pow (.var "a") (.app2 .mul (.var "i") (.fn "k" (.args [(.var "p")])))) (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "i") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.var "i") (.var "p"))))))]
  independent := ["a", "m", "b", "i", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .int (.var "i"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "a") (.var "x"))]
  priority := 200029
  description := "Rubi 4.17.3.0 1.1.1.1 #36"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#36"

/-- The heads `rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_01Rule036FunctionTimesTwoXPowersRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
