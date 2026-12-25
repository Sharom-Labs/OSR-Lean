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

/-- Rubi 4.17.3.0 5.1.5 #9 -/
def rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts : CalculusRule where
  id := "integration.rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:9"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.fn "Px" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206004
  description := "Rubi 4.17.3.0 5.1.5 #9"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#9"

/-- The heads `rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Rubi 4.17.3.0 5.1.5 #10 -/
def rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts : CalculusRule where
  id := "integration.rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:10"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.fn "Px" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206005
  description := "Rubi 4.17.3.0 5.1.5 #10"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#10"

/-- The heads `rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #9 -/
def rubi05_01_05Rule013PolynomialTimesPowerOfLinearInArcsinUnevaluated : CalculusRule where
  id := "integration.rubi05_01_05Rule013PolynomialTimesPowerOfLinearInArcsinUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "c", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]
  priority := 206006
  description := "RUBI 5.1.5 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:9" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#9"

/-- The heads `rubi05_01_05Rule013PolynomialTimesPowerOfLinearInArcsinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule013PolynomialTimesPowerOfLinearInArcsinUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #10 -/
def rubi05_01_05Rule014PolynomialTimesPowerOfLinearInArccosUnevaluated : CalculusRule where
  id := "integration.rubi05_01_05Rule014PolynomialTimesPowerOfLinearInArccosUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "c", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]
  priority := 206007
  description := "RUBI 5.1.5 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:10" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#10"

/-- The heads `rubi05_01_05Rule014PolynomialTimesPowerOfLinearInArccosUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule014PolynomialTimesPowerOfLinearInArccosUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Rubi 4.17.3.0 5.1.5 #15 -/
def rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts : CalculusRule where
  id := "integration.rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:15"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206008
  description := "Rubi 4.17.3.0 5.1.5 #15"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#15"

/-- The heads `rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Rubi 4.17.3.0 5.1.5 #16 -/
def rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts : CalculusRule where
  id := "integration.rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:16"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206009
  description := "Rubi 4.17.3.0 5.1.5 #16"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#16"

/-- The heads `rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Rubi 4.17.3.0 5.1.5 #17 -/
def rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts : CalculusRule where
  id := "integration.rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:17"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["f", "g", "p", "d", "e", "m", "a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)),
    .ne (.var "g") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206010
  description := "Rubi 4.17.3.0 5.1.5 #17"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#17"

/-- The heads `rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.1.5 #18 -/
def rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts : CalculusRule where
  id := "integration.rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:18"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["f", "g", "p", "d", "e", "m", "a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)),
    .ne (.var "g") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206011
  description := "Rubi 4.17.3.0 5.1.5 #18"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#18"

/-- The heads `rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.1.5 #19 -/
def rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts : CalculusRule where
  id := "integration.rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:19"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["f", "g", "h", "p", "a", "b", "c", "n", "d", "e"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "h"))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 206012
  description := "Rubi 4.17.3.0 5.1.5 #19"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#19"

/-- The heads `rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.1.5 #20 -/
def rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts : CalculusRule where
  id := "integration.rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:20"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["f", "g", "h", "p", "a", "b", "c", "n", "d", "e"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "h"))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 206013
  description := "Rubi 4.17.3.0 5.1.5 #20"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#20"

/-- The heads `rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts.heads : List HeadSemantics := []

/-- RUBI 5.1.5 #11 -/
def rubi05_01_05Rule021PolynomialTimesLinearPowerTimesPowerOfLinearInArcsinUnevaluated : CalculusRule where
  id := "integration.rubi05_01_05Rule021PolynomialTimesLinearPowerTimesPowerOfLinearInArcsinUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["d", "e", "m", "a", "b", "c", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "m")]
  priority := 206014
  description := "RUBI 5.1.5 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:11" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#11"

/-- The heads `rubi05_01_05Rule021PolynomialTimesLinearPowerTimesPowerOfLinearInArcsinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule021PolynomialTimesLinearPowerTimesPowerOfLinearInArcsinUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #12 -/
def rubi05_01_05Rule022PolynomialTimesLinearPowerTimesPowerOfLinearInArccosUnevaluated : CalculusRule where
  id := "integration.rubi05_01_05Rule022PolynomialTimesLinearPowerTimesPowerOfLinearInArccosUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["d", "e", "m", "a", "b", "c", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "m")]
  priority := 206015
  description := "RUBI 5.1.5 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:12" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#12"

/-- The heads `rubi05_01_05Rule022PolynomialTimesLinearPowerTimesPowerOfLinearInArccosUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule022PolynomialTimesLinearPowerTimesPowerOfLinearInArccosUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- Rubi 4.17.3.0 5.1.5 #23 -/
def rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts : CalculusRule where
  id := "integration.rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:23"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1")))]
  independent := ["f", "g", "m", "d", "e", "p", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.app2 .add (.app2 .mul (.int (-2)) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.gt (.var "m") (.int 3)),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206016
  description := "Rubi 4.17.3.0 5.1.5 #23"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#23"

/-- The heads `rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.1.5 #24 -/
def rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts : CalculusRule where
  id := "integration.rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:24"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1")))]
  independent := ["f", "g", "m", "d", "e", "p", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.app2 .add (.app2 .mul (.int (-2)) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.gt (.var "m") (.int 3)),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206017
  description := "Rubi 4.17.3.0 5.1.5 #24"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#24"

/-- The heads `rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.1.5 #45 -/
def rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByParts : CalculusRule where
  id := "integration.rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:45"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "m", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206038
  description := "Rubi 4.17.3.0 5.1.5 #45"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#45"

/-- The heads `rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.1.5 #46 -/
def rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByParts : CalculusRule where
  id := "integration.rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:46"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "m", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206039
  description := "Rubi 4.17.3.0 5.1.5 #46"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#46"

/-- The heads `rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.1.5 #49 -/
def rubi05_01_05Rule049FunctionTimesLinearInArcsinByParts : CalculusRule where
  id := "integration.rubi05_01_05Rule049FunctionTimesLinearInArcsinByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:49"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206042
  description := "Rubi 4.17.3.0 5.1.5 #49"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#49"

/-- The heads `rubi05_01_05Rule049FunctionTimesLinearInArcsinByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule049FunctionTimesLinearInArcsinByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.1.5 #50 -/
def rubi05_01_05Rule050FunctionTimesLinearInArccosByParts : CalculusRule where
  id := "integration.rubi05_01_05Rule050FunctionTimesLinearInArccosByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:50"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206043
  description := "Rubi 4.17.3.0 5.1.5 #50"
  provenance := releaseProvenance "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#50"

/-- The heads `rubi05_01_05Rule050FunctionTimesLinearInArccosByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule050FunctionTimesLinearInArccosByParts.heads : List HeadSemantics := []

/-- RUBI 5.1.5 #55 -/
def rubi05_01_05Rule051PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated : CalculusRule where
  id := "integration.rubi05_01_05Rule051PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))]
  priority := 206044
  description := "RUBI 5.1.5 #55"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:55" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#55"

/-- The heads `rubi05_01_05Rule051PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule051PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #56 -/
def rubi05_01_05Rule052PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated : CalculusRule where
  id := "integration.rubi05_01_05Rule052PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["d", "e", "p", "a", "b", "c", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))]
  priority := 206045
  description := "RUBI 5.1.5 #56"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:56" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#56"

/-- The heads `rubi05_01_05Rule052PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule052PolynomialTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #57 -/
def rubi05_01_05Rule053PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArcsinUnevaluated : CalculusRule where
  id := "integration.rubi05_01_05Rule053PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArcsinUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["f", "g", "d", "e", "p", "m", "a", "b", "c", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .int (.var "m"),
    .int (.var "n")]
  priority := 206046
  description := "RUBI 5.1.5 #57"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:57" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#57"

/-- The heads `rubi05_01_05Rule053PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArcsinUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule053PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArcsinUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #58 -/
def rubi05_01_05Rule054PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArccosUnevaluated : CalculusRule where
  id := "integration.rubi05_01_05Rule054PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArccosUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["f", "g", "d", "e", "p", "m", "a", "b", "c", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.int 0),
    .int (.var "m"),
    .int (.var "n")]
  priority := 206047
  description := "RUBI 5.1.5 #58"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:58" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#58"

/-- The heads `rubi05_01_05Rule054PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArccosUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi05_01_05Rule054PolynomialTimesPowerOfBinomialInQuadraticBinomialTimesPowerOfLinearInArccosUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #41 -/
def rubi05_01_05UnreleasedRule041PolynomialTimesLinearInArcsinByParts : CalculusRule where
  id := "integration.rubi05_01_05UnreleasedRule041PolynomialTimesLinearInArcsinByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:41"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.fn "Px" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206058
  description := "RUBI 5.1.5 #41"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:41" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#41"

/-- The heads `rubi05_01_05UnreleasedRule041PolynomialTimesLinearInArcsinByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05UnreleasedRule041PolynomialTimesLinearInArcsinByParts.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #42 -/
def rubi05_01_05UnreleasedRule042PolynomialTimesLinearInArccosByParts : CalculusRule where
  id := "integration.rubi05_01_05UnreleasedRule042PolynomialTimesLinearInArccosByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:42"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.fn "Px" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206059
  description := "RUBI 5.1.5 #42"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:42" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#42"

/-- The heads `rubi05_01_05UnreleasedRule042PolynomialTimesLinearInArccosByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05UnreleasedRule042PolynomialTimesLinearInArccosByParts.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #43 -/
def rubi05_01_05UnreleasedRule043PolynomialTimesLinearPowerTimesLinearInArcsinByParts : CalculusRule where
  id := "integration.rubi05_01_05UnreleasedRule043PolynomialTimesLinearPowerTimesLinearInArcsinByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:43"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206060
  description := "RUBI 5.1.5 #43"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:43" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#43"

/-- The heads `rubi05_01_05UnreleasedRule043PolynomialTimesLinearPowerTimesLinearInArcsinByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05UnreleasedRule043PolynomialTimesLinearPowerTimesLinearInArcsinByParts.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #44 -/
def rubi05_01_05UnreleasedRule044PolynomialTimesLinearPowerTimesLinearInArccosByParts : CalculusRule where
  id := "integration.rubi05_01_05UnreleasedRule044PolynomialTimesLinearPowerTimesLinearInArccosByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:44"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "c"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206061
  description := "RUBI 5.1.5 #44"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:44" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#44"

/-- The heads `rubi05_01_05UnreleasedRule044PolynomialTimesLinearPowerTimesLinearInArccosByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05UnreleasedRule044PolynomialTimesLinearPowerTimesLinearInArccosByParts.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 5.1.5 #45 -/
def rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByParts : CalculusRule where
  id := "integration.rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:45"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["f", "g", "p", "d", "e", "m", "a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)),
    .ne (.var "g") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206062
  description := "RUBI 5.1.5 #45"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:45" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#45"

/-- The heads `rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByParts.heads : List HeadSemantics := []

/-- RUBI 5.1.5 #46 -/
def rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByParts : CalculusRule where
  id := "integration.rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:46"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["f", "g", "p", "d", "e", "m", "a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)),
    .ne (.var "g") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206063
  description := "RUBI 5.1.5 #46"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:46" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#46"

/-- The heads `rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByParts.heads : List HeadSemantics := []

/-- RUBI 5.1.5 #47 -/
def rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts : CalculusRule where
  id := "integration.rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:47"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["f", "g", "h", "p", "a", "b", "c", "n", "d", "e"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "h"))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 206064
  description := "RUBI 5.1.5 #47"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:47" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#47"

/-- The heads `rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts.heads : List HeadSemantics := []

/-- RUBI 5.1.5 #48 -/
def rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts : CalculusRule where
  id := "integration.rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:48"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .mul (.var "h") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["f", "g", "h", "p", "a", "b", "c", "n", "d", "e"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "h"))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 206065
  description := "RUBI 5.1.5 #48"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:48" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#48"

/-- The heads `rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts.heads : List HeadSemantics := []

/-- RUBI 5.1.5 #49 -/
def rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts : CalculusRule where
  id := "integration.rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:49"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1")))]
  independent := ["f", "g", "m", "d", "e", "p", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.app2 .add (.app2 .mul (.int (-2)) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.gt (.var "m") (.int 3)),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206066
  description := "RUBI 5.1.5 #49"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:49" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#49"

/-- The heads `rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads : List HeadSemantics := []

/-- RUBI 5.1.5 #50 -/
def rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts : CalculusRule where
  id := "integration.rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:50"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1")))]
  independent := ["f", "g", "m", "d", "e", "p", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.app2 .add (.app2 .mul (.int (-2)) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.gt (.var "m") (.int 3)),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206067
  description := "RUBI 5.1.5 #50"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:50" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#50"

/-- The heads `rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads : List HeadSemantics := []

/-- RUBI 5.1.5 #51 -/
def rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts : CalculusRule where
  id := "integration.rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:51"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "m", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206068
  description := "RUBI 5.1.5 #51"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:51" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#51"

/-- The heads `rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts.heads : List HeadSemantics := []

/-- RUBI 5.1.5 #52 -/
def rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts : CalculusRule where
  id := "integration.rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:52"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "m", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206069
  description := "RUBI 5.1.5 #52"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:52" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#52"

/-- The heads `rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts.heads : List HeadSemantics := []

/-- RUBI 5.1.5 #53 -/
def rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts : CalculusRule where
  id := "integration.rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:53"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206070
  description := "RUBI 5.1.5 #53"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:53" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#53"

/-- The heads `rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts.heads : List HeadSemantics := []

/-- RUBI 5.1.5 #54 -/
def rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts : CalculusRule where
  id := "integration.rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:54"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206071
  description := "RUBI 5.1.5 #54"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:54" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#54"

/-- The heads `rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts` uses, with their registered meanings. -/
noncomputable def rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts.heads : List HeadSemantics := []

end

end OSR.Rubi
