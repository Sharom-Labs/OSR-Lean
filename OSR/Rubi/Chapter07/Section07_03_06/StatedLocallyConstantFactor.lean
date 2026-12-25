module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 7.3.3 #12 -/
def rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))) (.pow (.pow (.var "x") (.var "p")) (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1)))))]
  priority := 207550
  description := "RUBI 7.3.3 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:12" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#12"

noncomputable def rubi07_03_06Rule012FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.6 #39 -/
def rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.var "n"))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "p"))))) (.int (-1)))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2))))]
  priority := 207575
  description := "Rubi 4.17.3.0 7.3.6 #39"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#39"

noncomputable def rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 7.3.6 #40 -/
def rubi07_03_06Rule040FunctionTimesBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule040FunctionTimesBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "x") (.int 2))))]
  priority := 207576
  description := "Rubi 4.17.3.0 7.3.6 #40"
  provenance := releaseProvenance "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#40"

noncomputable def rubi07_03_06Rule040FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #70 -/
def rubi07_03_06Rule076FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule076FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:70"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .ne (.var "a") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  priority := 207612
  description := "RUBI 7.3.3 #70"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:70" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#70"

noncomputable def rubi07_03_06Rule076FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #77 -/
def rubi07_03_06Rule083ExpOfArccothOfLinearRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule083ExpOfArccothOfLinearRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:77"
  shape := .antiderivRec; x := "x"
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["n", "c", "a", "b"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")))]
  priority := 207619
  description := "RUBI 7.3.3 #77"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:77" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#77"

noncomputable def rubi07_03_06Rule083ExpOfArccothOfLinearRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #79 -/
def rubi07_03_06Rule085LinearPowerTimesExpOfArccothOfLinearRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule085LinearPowerTimesExpOfArccothOfLinearRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:79"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["d", "e", "m", "n", "c", "a", "b"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")))]
  priority := 207621
  description := "RUBI 7.3.3 #79"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:79" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#79"

noncomputable def rubi07_03_06Rule085LinearPowerTimesExpOfArccothOfLinearRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #80 -/
def rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:80"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.int (-1)))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.app2 .add (.app2 .add (.int (-1)) (.var "a")) (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.app2 .add (.int 1) (.var "a")) (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))))]
  independent := ["c", "d", "e", "p", "n", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.var "e") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))))) (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.int (-1)))) (.int 0)),
    .ne (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.int (-1)))) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.int (-1)) (.var "a")) (.app2 .mul (.var "b") (.var "x"))), (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")))]
  priority := 207622
  description := "RUBI 7.3.3 #80"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:80" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#80"

noncomputable def rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #33 -/
def rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting : CalculusRule where
  id := "integration.rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207571
  description := "RUBI 7.3.3 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:33" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#33"

/-- The heads `rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
