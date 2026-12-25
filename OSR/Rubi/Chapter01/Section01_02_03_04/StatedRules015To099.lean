module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.3.4 #21 -/
def rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.pow (.var "x") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.fn "r" (.args [(.var "m"), (.var "n")]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n")))))))))]
  independent := ["m", "d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.int (.fn "r" (.args [(.var "m"), (.var "n")])),
    .ge (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 0),
    .gt (.var "n") (.fn "r" (.args [(.var "m"), (.var "n")])),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0),
    .int (.fn "r" (.args [(.var "m"), (.var "n")])),
    .defined (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))),
    .defined (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p")),
    .defined (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))]
  priority := 202824
  description := "RUBI 1.2.3.4 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:21" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#21"

/-- The heads `rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #22 -/
def rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.pow (.var "x") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.fn "r" (.args [(.var "m"), (.var "n")]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n")))))))))]
  independent := ["m", "d", "e", "n", "q", "a", "c", "n2", "p"]
  conditions := [.int (.fn "r" (.args [(.var "m"), (.var "n")])),
    .ge (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 0),
    .gt (.var "n") (.fn "r" (.args [(.var "m"), (.var "n")])),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0),
    .int (.fn "r" (.args [(.var "m"), (.var "n")])),
    .defined (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))),
    .defined (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p")),
    .defined (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))]
  priority := 202825
  description := "RUBI 1.2.3.4 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:22" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#22"

/-- The heads `rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #23 -/
def rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction : CalculusRule where
  id := "integration.rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.pow (.var "x") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .mul (.int 2) (.var "p")))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")]))))) (.pow (.var "n") (.int (-1)))) (.int 1)))) (.pow (.var "e") (.app2 .mul (.int 2) (.var "p")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")]))))) (.pow (.var "n") (.int (-1)))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")]))))))) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n")))))))))]
  independent := ["m", "d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.int (.fn "r" (.args [(.var "m"), (.var "n")])),
    .ge (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 0),
    .gt (.var "n") (.fn "r" (.args [(.var "m"), (.var "n")])),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0),
    .int (.fn "r" (.args [(.var "m"), (.var "n")])),
    .ne (.var "d") (.int 0),
    .defined (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p")),
    .ne (.var "e") (.int 0),
    .defined (.pow (.var "e") (.app2 .mul (.int 2) (.var "p"))),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))]
  priority := 202826
  description := "RUBI 1.2.3.4 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:23" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#23"

/-- The heads `rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #24 -/
def rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.pow (.var "x") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.app2 .mul (.int 2) (.var "p")))) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.pow (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")]))))) (.pow (.var "n") (.int (-1)))) (.int 1)))) (.pow (.var "e") (.app2 .mul (.int 2) (.var "p")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")]))))) (.pow (.var "n") (.int (-1)))))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p"))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")]))))))) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 1))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.fn "r" (.args [(.var "m"), (.var "n")])) (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n")))))))))]
  independent := ["m", "d", "e", "n", "q", "a", "c", "n2", "p"]
  conditions := [.int (.fn "r" (.args [(.var "m"), (.var "n")])),
    .ge (.fn "r" (.args [(.var "m"), (.var "n")])) (.int 0),
    .gt (.var "n") (.fn "r" (.args [(.var "m"), (.var "n")])),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1)))),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0),
    .int (.fn "r" (.args [(.var "m"), (.var "n")])),
    .ne (.var "d") (.int 0),
    .defined (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.var "p")),
    .ne (.var "e") (.int 0),
    .defined (.pow (.var "e") (.app2 .mul (.int 2) (.var "p"))),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "m"), (.var "n")])))) (.pow (.var "n") (.int (-1))))]
  priority := 202827
  description := "RUBI 1.2.3.4 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:24" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#24"

/-- The heads `rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #88 -/
def rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:88"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "v1") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["u0", "u1", "m", "d", "e", "v0", "v1", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "u1") (.var "v0")))) (.int 0), .ne (.var "v1") (.int 0)]
  offCutComplex := [(.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))]
  priority := 202907
  description := "RUBI 1.2.3.4 #88"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:88" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#88"

/-- The heads `rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #89 -/
def rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:89"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "v1") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["u0", "u1", "m", "d", "e", "v0", "v1", "n", "q", "a", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.var "u1") (.var "v0")),
    .ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202908
  description := "RUBI 1.2.3.4 #89"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:89" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#89"

/-- The heads `rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution.heads : List HeadSemantics := []

/-- RUBI 1.2.3.4 #89 for an integer `m` or a positive quotient `u1 / v1`. -/
def rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:89"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "v1") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["u0", "u1", "m", "d", "e", "v0", "v1", "n", "q", "a", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.var "u1") (.var "v0")),
    .ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .or (.int (.var "m")) (.gt (.app2 .mul (.var "u1") (.pow (.var "v1") (.int (-1)))) (.int 0))]
  priority := 202908
  description := "RUBI 1.2.3.4 #89"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:89" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#89"

/-- The heads `rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionNondegenerate.heads : List HeadSemantics := rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution.heads

end

end OSR.Rubi
