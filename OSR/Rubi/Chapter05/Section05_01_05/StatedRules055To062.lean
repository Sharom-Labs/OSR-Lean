module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.1.5 u (a+b arcsin(c x))^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.1.5 #59 -/
def rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting : CalculusRule where
  id := "integration.rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))) (.var "n")) (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))))]
  independent := ["c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "c") (.int 0)]
  priority := 206048
  description := "RUBI 5.1.5 #59"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:59" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#59"

/-- The heads `rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule055PolynomialTimesArcsinPowerOverPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #60 -/
def rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting : CalculusRule where
  id := "integration.rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))) (.var "n")) (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))))]
  independent := ["c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "c") (.int 0)]
  priority := 206049
  description := "RUBI 5.1.5 #60"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:60" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#60"

/-- The heads `rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule056PolynomialTimesArccosPowerOverPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #35 -/
def rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated : CalculusRule where
  id := "integration.rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206050
  description := "RUBI 5.1.5 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:35" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#35"

/-- The heads `rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule057PolynomialTimesPowerOfLinearInArcsinOverPolynomialUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #36 -/
def rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated : CalculusRule where
  id := "integration.rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206051
  description := "RUBI 5.1.5 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:36" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#36"

/-- The heads `rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule058PolynomialTimesPowerOfLinearInArccosOverPolynomialUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #61 -/
def rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting : CalculusRule where
  id := "integration.rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))) (.var "n"))) (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))))]
  independent := ["d", "e", "p", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206052
  description := "RUBI 5.1.5 #61"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:61" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#61"

/-- The heads `rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule059PolynomialTimesQuadraticBinomialPowerTimesArcsinPowerOverPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #62 -/
def rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting : CalculusRule where
  id := "integration.rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))) (.var "n"))) (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))))]
  independent := ["d", "e", "p", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206053
  description := "RUBI 5.1.5 #62"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:62" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#62"

/-- The heads `rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule060PolynomialTimesQuadraticBinomialPowerTimesArccosPowerOverPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #37 -/
def rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting : CalculusRule where
  id := "integration.rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206054
  description := "RUBI 5.1.5 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:37" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#37"

/-- The heads `rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule061TwoPolynomialPowersTimesPowerOfLinearInArcsinOverPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #38 -/
def rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting : CalculusRule where
  id := "integration.rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206055
  description := "RUBI 5.1.5 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:38" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#38"

/-- The heads `rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule062TwoPolynomialPowersTimesPowerOfLinearInArccosOverPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

end

end OSR.Rubi
