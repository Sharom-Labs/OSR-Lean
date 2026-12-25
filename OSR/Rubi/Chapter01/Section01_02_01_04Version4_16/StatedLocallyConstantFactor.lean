module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.2.1.4: a locally constant factor taken out of the integral (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.4 #53 -/
def rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "b", "c", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .ne (.app2 .mul (.var "e") (.var "g")) (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.pow (.var "x") (.int 2))))]
  priority := 201981
  description := "RUBI 1.2.1.4 #53"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:53" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#53"

/-- The heads `rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.2.1.4 #54 -/
def rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "c", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .ne (.app2 .mul (.var "e") (.var "g")) (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.pow (.var "x") (.int 2))))]
  priority := 201982
  description := "RUBI 1.2.1.4 #54"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:54" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#54"

/-- The heads `rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.2.1.4 #67 -/
def rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.pow (.var "x") (.int 3)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "n")) (.pow (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.pow (.var "x") (.int 3)))) (.var "p"))))]
  independent := ["g", "n", "d", "e", "m", "a", "b", "c", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.int 0),
    .ne (.app2 .mul (.var "c") (.var "e")) (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.pow (.var "x") (.int 3))))]
  priority := 201995
  description := "RUBI 1.2.1.4 #67"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:67" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#67"

/-- The heads `rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.2.1.4 #2 -/
def rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x"))) (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x"))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "b", "c", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x")))]
  priority := 201930
  description := "RUBI 1.2.1.4 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:2" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#2"

/-- The heads `rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.2.1.4 #45 -/
def rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "e") (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "b", "c", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x")))]
  priority := 201973
  description := "RUBI 1.2.1.4 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:45" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#45"

/-- The heads `rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.2.1.4 #46 -/
def rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "e") (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["d", "e", "m", "f", "g", "n", "a", "c", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x")))]
  priority := 201974
  description := "RUBI 1.2.1.4 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:46" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#46"

/-- The heads `rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.2.1.4 #43 -/
def rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))) (.var "p"))))]
  independent := ["e", "m", "f", "g", "n", "b", "c", "p"]
  conditions := [.ne (.var "c") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))]
  priority := 201971
  description := "RUBI 1.2.1.4 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:43" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#43"

noncomputable def rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.2.1.4 #107 -/
def rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:107"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "n")) (.pow (.pow (.var "x") (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "d") (.pow (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "x")) (.pow (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))) (.app2 .mul (.int (-1)) (.var "m")))))]
  independent := ["g", "n", "d", "e", "m", "a", "c", "p"]
  conditions := [.or (.int (.var "n")) (.defined (.app1 .ln (.var "g"))),
    .ne (.var "g") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  excluded := [(.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2))))]
  offCutComplex := [(.var "x")]
  priority := 202035
  description := "RUBI 1.2.1.4 #107"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:107" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#107"

noncomputable def rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
