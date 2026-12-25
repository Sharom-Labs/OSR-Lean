module

public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.4 #2 -/
def rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.var "b") (.fn "k" (.args [(.var "p")])))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.var "x") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["e", "m", "b", "n", "p", "c", "d", "q"]
  conditions := [.or (.int (.var "m")) (.gt (.var "e") (.int 0)),
    .nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .int (.fn "k" (.args [(.var "p")])),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201194
  description := "RUBI 1.1.3.4 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:2" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#2"

/-- The heads `rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #3 -/
def rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["e", "m", "b", "n", "p", "c", "d", "q"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .or (.int (.var "m")) (.defined (.app1 .ln (.var "e"))),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 201195
  description := "RUBI 1.1.3.4 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:3" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#3"

/-- The heads `rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #12 -/
def rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201199
  description := "RUBI 1.1.3.4 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:12" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#12"

/-- The heads `rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule007XPowerTimesTwoBinomialPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #22 -/
def rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .or (.or (.nint (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.nrat (.var "m"))) (.int (.var "n")),
    .or (.or (.nint (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.nrat (.var "m"))) (.gt (.var "n") (.int 0)),
    .or (.or (.nint (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.nrat (.var "m"))) (.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.nint (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.nrat (.var "m"))) (.gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.nint (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.nrat (.var "m"))) (.ge (.var "m") (.int (-1))),
    .or (.or (.nint (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.nrat (.var "m"))) (.ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "m")),
    .or (.or (.ne (.var "p") (.app2 .mul (.int (-5)) (.pow (.int 4) (.int (-1))))) (.nrat (.var "m"))) (.int (.var "n")),
    .or (.or (.ne (.var "p") (.app2 .mul (.int (-5)) (.pow (.int 4) (.int (-1))))) (.nrat (.var "m"))) (.gt (.var "n") (.int 0)),
    .or (.or (.ne (.var "p") (.app2 .mul (.int (-5)) (.pow (.int 4) (.int (-1))))) (.nrat (.var "m"))) (.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.ne (.var "p") (.app2 .mul (.int (-5)) (.pow (.int 4) (.int (-1))))) (.nrat (.var "m"))) (.gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.ne (.var "p") (.app2 .mul (.int (-5)) (.pow (.int 4) (.int (-1))))) (.nrat (.var "m"))) (.ge (.var "m") (.int (-1))),
    .or (.or (.ne (.var "p") (.app2 .mul (.int (-5)) (.pow (.int 4) (.int (-1))))) (.nrat (.var "m"))) (.ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "m")),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201207
  description := "RUBI 1.1.3.4 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:22" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#22"

/-- The heads `rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #23 -/
def rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a1")) (.var "a2")) (.var "d")))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "b1")) (.var "b2")) (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["e", "m", "a1", "b1", "non2", "p", "a2", "b2", "c", "d", "n"]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .or (.or (.nint (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.nrat (.var "m"))) (.int (.var "n")),
    .or (.or (.nint (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.nrat (.var "m"))) (.gt (.var "n") (.int 0)),
    .or (.or (.nint (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.nrat (.var "m"))) (.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.nint (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.nrat (.var "m"))) (.gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.nint (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.nrat (.var "m"))) (.ge (.var "m") (.int (-1))),
    .or (.or (.nint (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.nrat (.var "m"))) (.ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "m")),
    .or (.or (.ne (.var "p") (.app2 .mul (.int (-5)) (.pow (.int 4) (.int (-1))))) (.nrat (.var "m"))) (.int (.var "n")),
    .or (.or (.ne (.var "p") (.app2 .mul (.int (-5)) (.pow (.int 4) (.int (-1))))) (.nrat (.var "m"))) (.gt (.var "n") (.int 0)),
    .or (.or (.ne (.var "p") (.app2 .mul (.int (-5)) (.pow (.int 4) (.int (-1))))) (.nrat (.var "m"))) (.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.ne (.var "p") (.app2 .mul (.int (-5)) (.pow (.int 4) (.int (-1))))) (.nrat (.var "m"))) (.gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.ne (.var "p") (.app2 .mul (.int (-5)) (.pow (.int 4) (.int (-1))))) (.nrat (.var "m"))) (.ge (.var "m") (.int (-1))),
    .or (.or (.ne (.var "p") (.app2 .mul (.int (-5)) (.pow (.int 4) (.int (-1))))) (.nrat (.var "m"))) (.ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.var "m")),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "non2") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201208
  description := "RUBI 1.1.3.4 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:23" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#23"

/-- The heads `rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #26 -/
def rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluated : CalculusRule where
  id := "integration.rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))))) (.nrat (.var "m")),
    .or (.or (.int (.var "m")) (.gt (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.int 0))) (.nrat (.var "m"))]
  priority := 201211
  description := "RUBI 1.1.3.4 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:26" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#26"

/-- The heads `rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #77 -/
def rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:77"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n")))) (.pow (.pow (.var "e") (.var "n")) (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n")))) (.pow (.pow (.var "e") (.var "n")) (.int (-1))))) (.var "q"))))]
  substs := [("I1", (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .rat (.var "m"),
    .nint (.var "m"),
    .int (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201216
  description := "RUBI 1.1.3.4 #77"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:77" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#77"

/-- The heads `rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 1.1.3.4 #30 -/
def rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0),
    .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201217
  description := "RUBI 1.1.3.4 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:30" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#30"

/-- The heads `rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #31 -/
def rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.int 1))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 1),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201218
  description := "RUBI 1.1.3.4 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:31" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#31"

/-- The heads `rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #32 -/
def rubi01_01_03_04Rule029XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule029XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0),
    .gt (.int 1) (.var "q"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201219
  description := "RUBI 1.1.3.4 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:32" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#32"

/-- The heads `rubi01_01_03_04Rule029XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule029XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #33 -/
def rubi01_01_03_04Rule030XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule030XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .mul (.int 2) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201220
  description := "RUBI 1.1.3.4 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:33" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#33"

/-- The heads `rubi01_01_03_04Rule030XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule030XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #34 -/
def rubi01_01_03_04Rule031XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule031XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ge (.var "n") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)),
    .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201221
  description := "RUBI 1.1.3.4 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:34" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#34"

/-- The heads `rubi01_01_03_04Rule031XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule031XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #35 -/
def rubi01_01_03_04Rule032XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule032XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201222
  description := "RUBI 1.1.3.4 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:35" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#35"

/-- The heads `rubi01_01_03_04Rule032XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule032XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #36 -/
def rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.app2 .mul (.pow (.var "e") (.var "n")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "q"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.var "q"))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "q") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201223
  description := "RUBI 1.1.3.4 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:36" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#36"

/-- The heads `rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #37 -/
def rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "c") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "n")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.var "q"))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "q") (.int 1),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201224
  description := "RUBI 1.1.3.4 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:37" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#37"

/-- The heads `rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #38 -/
def rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "q"))))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "q") (.int 0),
    .gt (.int 1) (.var "q"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201225
  description := "RUBI 1.1.3.4 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:38" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#38"

/-- The heads `rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #39 -/
def rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q")))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "n") (.pow (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q")))) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "q") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.var "q")))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "q") (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201226
  description := "RUBI 1.1.3.4 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:39" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#39"

/-- The heads `rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #40 -/
def rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q")))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q")))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.var "q"))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "c") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "d")) (.var "n")) (.app2 .add (.var "p") (.var "q")))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "q") (.int 1),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201227
  description := "RUBI 1.1.3.4 #40"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:40" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#40"

/-- The heads `rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #41 -/
def rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q")))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.var "n"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q")))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "q")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "q") (.int 0),
    .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201228
  description := "RUBI 1.1.3.4 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:41" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#41"

/-- The heads `rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #42 -/
def rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q")))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .mul (.int 2) (.var "n")))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q")))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.int 1)))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201229
  description := "RUBI 1.1.3.4 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:42" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#42"

/-- The heads `rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #43 -/
def rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "q"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201230
  description := "RUBI 1.1.3.4 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:43" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#43"

/-- The heads `rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #46 -/
def rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "n")) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.var "n"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["e", "m", "c", "d", "n", "q", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ge (.var "m") (.var "n"),
    .ge (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201233
  description := "RUBI 1.1.3.4 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:46" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#46"

/-- The heads `rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #47 -/
def rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n", "p", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201234
  description := "RUBI 1.1.3.4 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:47" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#47"

/-- The heads `rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #48 -/
def rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n", "p", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201235
  description := "RUBI 1.1.3.4 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:48" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#48"

/-- The heads `rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #86 -/
def rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:86"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))))) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.app2 .add (.var "m") (.int 1))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.var "q"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))))) (.app2 .add (.app2 .add (.app2 .add (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int (-1))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.rat (.var "p"), .int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))), .int (.var "q"), .ne (.var "n") (.int 0), .ne (.var "a") (.int 0)]
  priority := 201246
  description := "RUBI 1.1.3.4 #86"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:86" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#86"

/-- The heads `rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule056XPowerTimesTwoBinomialPowersSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 1.1.3.4 #87 -/
def rubi01_01_03_04Rule058XPowerTimesTwoBinomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_04Rule058XPowerTimesTwoBinomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:87"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))) (.var "n"))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))) (.var "n"))))) (.var "q"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))) (.int (-1)))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.rat (.var "m"), .ne (.var "e") (.int 0), .or (.int (.var "n")) (.gt (.var "e") (.int 0))]
  priority := 201248
  description := "RUBI 1.1.3.4 #87"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:87" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#87"

/-- The heads `rubi01_01_03_04Rule058XPowerTimesTwoBinomialPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule058XPowerTimesTwoBinomialPowersSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 1.1.3.4 #53 -/
def rubi01_01_03_04Rule059XPowerTimesTwoBinomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_04Rule059XPowerTimesTwoBinomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:53"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.pow (.var "x") (.int (-1))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "q"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := []
  offCutComplex := [(.var "x")]
  priority := 201249
  description := "RUBI 1.1.3.4 #53"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:53" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#53"

/-- The heads `rubi01_01_03_04Rule059XPowerTimesTwoBinomialPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule059XPowerTimesTwoBinomialPowersSubstitution.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #88 -/
def rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:88"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n"))))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201250
  description := "RUBI 1.1.3.4 #88"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:88" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#88"

/-- The heads `rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule060XPowerTimesTwoBinomialPowersSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 1.1.3.4 #54 -/
def rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .rat (.var "n"),
    .nint (.var "n"),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201251
  description := "RUBI 1.1.3.4 #54"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:54" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#54"

/-- The heads `rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule061XPowerTimesTwoBinomialPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #56 -/
def rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))),
    .nint (.var "n"),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201253
  description := "RUBI 1.1.3.4 #56"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:56" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#56"

/-- The heads `rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule064XPowerTimesTwoBinomialPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #57 -/
def rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.int 1))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 1),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201254
  description := "RUBI 1.1.3.4 #57"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:57" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#57"

/-- The heads `rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #58 -/
def rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0),
    .gt (.int 1) (.var "q"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201255
  description := "RUBI 1.1.3.4 #58"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:58" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#58"

/-- The heads `rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #59 -/
def rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201256
  description := "RUBI 1.1.3.4 #59"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:59" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#59"

/-- The heads `rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #60 -/
def rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q")))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "n") (.pow (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q")))) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "q") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.var "q")))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.var "q") (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201257
  description := "RUBI 1.1.3.4 #60"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:60" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#60"

/-- The heads `rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #61 -/
def rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction : CalculusRule where
  id := "integration.rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q")))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q")))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.var "q"))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "c") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "d")) (.var "n")) (.app2 .add (.var "p") (.var "q")))) (.pow (.var "x") (.var "n"))))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.var "q") (.int 1),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201258
  description := "RUBI 1.1.3.4 #61"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:61" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#61"

/-- The heads `rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #66 -/
def rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "q"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .or (.int (.var "p")) (.defined (.app1 .ln (.var "a"))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1)))))]
  priority := 201263
  description := "RUBI 1.1.3.4 #66"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:66" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#66"

/-- The heads `rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule075XPowerTimesTwoBinomialPowersRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 1.1.3.4 #81 -/
def rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m:81"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "mn")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "q"))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "mn", "q"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .or (.int (.var "m")) (.defined (.app1 .ln (.var "e"))),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 201268
  description := "Rubi 4.17.3.0 1.1.3.4 #81"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#81"

/-- The heads `rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 1.1.3.4 #71 -/
def rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting : CalculusRule where
  id := "integration.rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:71"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "mn")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "q"))))]
  independent := ["e", "m", "a", "b", "n", "p", "c", "d", "mn", "q"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .or (.int (.var "m")) (.defined (.app1 .ln (.var "e"))),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 201272
  description := "RUBI 1.1.3.4 #71"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:71" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#71"

/-- The heads `rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
