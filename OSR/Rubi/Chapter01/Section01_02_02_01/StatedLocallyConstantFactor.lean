module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section

/-! # Rubi section 1.2.2.1: a locally constant factor taken out of the integral (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.2.1 #8 -/
def rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n"))) (.pow (.var "b") (.int (-1))))) (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n"))) (.pow (.var "b") (.int (-1))))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "n", "c", "n2", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n"))) (.pow (.var "b") (.int (-1)))))]
  priority := 202180
  description := "Rubi 4.17.3.0 1.2.2.1 #8"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#8"

/-- The heads `rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.2.2.1 #2 -/
def rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "b") (.int (-1))))) (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "b") (.int (-1))))) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.var "b") (.int (-1)))))]
  priority := 202215
  description := "RUBI 1.2.2.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:2" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#2"

/-- The heads `rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 1.2.2.1 #20 -/
def rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.pow (.var "e") (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "n", "q", "a", "c", "n2", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))), (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n"))))]
  priority := 202191
  description := "Rubi 4.17.3.0 1.2.2.1 #20"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#20"

/-- The heads `rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 1.2.2.1 #19 -/
def rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.pow (.var "e") (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))), (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n"))))]
  priority := 202190
  description := "Rubi 4.17.3.0 1.2.2.1 #19"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#19"

/-- The heads `rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 1.2.2.1 #6 -/
def rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int 2) (.var "p"))))))]
  independent := ["u", "d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))]
  priority := 202178
  description := "Rubi 4.17.3.0 1.2.2.1 #6"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#6"

noncomputable def rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 1.2.2.1 #13 -/
def rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting : CalculusRule where
  id := "integration.rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))) (.pow (.var "a") (.int (-1))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))) (.pow (.var "a") (.int (-1))))) (.int 2)) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .defined (.app1 .ln (.var "a")),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))) (.pow (.var "a") (.int (-1)))))]
  priority := 202185
  description := "Rubi 4.17.3.0 1.2.2.1 #13"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#13"

noncomputable def rubi01_02_02_01Rule013QuadraticBinomialOverSqrtQuarticBinomialRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 1.2.2.1 #27 -/
def rubi01_02_02_01Rule027QuarticPowerRewriting : CalculusRule where
  id := "integration.rubi01_02_02_01Rule027QuarticPowerRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:27"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["b", "c", "p"]
  conditions := [.ne (.var "c") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))]
  priority := 202197
  description := "Rubi 4.17.3.0 1.2.2.1 #27"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#27"

noncomputable def rubi01_02_02_01Rule027QuarticPowerRewriting.heads : List HeadSemantics := []

def rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:9"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  result := .app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int (2)))) (.pow (.var "c") (.int (-1)))) (.var "q")) (.var "I1")
  integrals := [("I1",.app2 .mul (.var "u") (.pow (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.var "n")))) (.var "p")))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "p") (.var "q")) (.int 0),
    .or (.int (.var "q")) (.gt (.var "d") (.int 0)),
    .or (.int (.var "q")) (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "c") (.int (-1)))) (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "c") (.int (-1)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  independent := ["a", "c", "d", "e", "n", "n2", "p", "q", "u"]
  offCutComplex := [(.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.var "n"))))]
  priority := 1423
  description := "Shift powers and cancel correlated affine factors in a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

noncomputable def rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
