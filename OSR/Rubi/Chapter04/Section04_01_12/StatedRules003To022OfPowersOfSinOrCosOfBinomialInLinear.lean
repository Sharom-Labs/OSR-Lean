module

public import OSR.Core.Calculus
public import OSR.Rubi.Chapter04.Section04_01_12.Lemmas.Provenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

/-- `d (e + f x)^2`. -/
abbrev Section04_01_12.dTimesSquareOfEPlusFTimesX : Expr := Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.squareExpression (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") Toolkit.variableX)))

/-- `d x^n`. -/
abbrev Section04_01_12.dTimesXPowerN : Expr := Toolkit.productExpression (Toolkit.variableExpression "d") (.pow Toolkit.variableX (Toolkit.variableExpression "n"))

/-- `Int[Sin[c + d (e + f x)^2], x] := Sin[c] Int[Cos[d (e + f x)^2], x]
+ Cos[c] Int[Sin[d (e + f x)^2], x]`. -/
def rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion : CalculusRule where
  id := "integration.rubi04_01_12Rule003SinOfQuadraticBinomialInLinearExpansion"; legacyId := some s!"{Section04_01_12.rubiSourceSection}:3"; shape := .antiderivRec
  x := "x"; body := Toolkit.sineExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") Section04_01_12.dTimesSquareOfEPlusFTimesX)
  result := Toolkit.sumExpression (Toolkit.productExpression (Toolkit.sineExpression (Toolkit.variableExpression "c")) (Toolkit.variableExpression "I1")) (Toolkit.productExpression (Toolkit.cosineExpression (Toolkit.variableExpression "c")) (Toolkit.variableExpression "I2"))
  integrals := [("I1", Toolkit.cosineExpression Section04_01_12.dTimesSquareOfEPlusFTimesX), ("I2", Toolkit.sineExpression Section04_01_12.dTimesSquareOfEPlusFTimesX)]
  independent := ["c", "d", "e", "f"]; priority := 140
  description := "sin(c + u) = sin c cos u + cos c sin u under the integral"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi s!"{Section04_01_12.rubiSourceSection}:3" s!"{Section04_01_12.rubiSourceFile}#3"

/-- `Int[Cos[c + d (e + f x)^2], x] := Cos[c] Int[Cos[…], x] - Sin[c] Int[Sin[…], x]`. -/
def rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion : CalculusRule where
  id := "integration.rubi04_01_12Rule004CosOfQuadraticBinomialInLinearExpansion"; legacyId := some s!"{Section04_01_12.rubiSourceSection}:4"; shape := .antiderivRec
  x := "x"; body := Toolkit.cosineExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") Section04_01_12.dTimesSquareOfEPlusFTimesX)
  result := Toolkit.sumExpression (Toolkit.productExpression (Toolkit.cosineExpression (Toolkit.variableExpression "c")) (Toolkit.variableExpression "I1")) (Toolkit.productExpression (Toolkit.negativeExpression (Toolkit.sineExpression (Toolkit.variableExpression "c"))) (Toolkit.variableExpression "I2"))
  integrals := [("I1", Toolkit.cosineExpression Section04_01_12.dTimesSquareOfEPlusFTimesX), ("I2", Toolkit.sineExpression Section04_01_12.dTimesSquareOfEPlusFTimesX)]
  independent := ["c", "d", "e", "f"]; priority := 150
  description := "cos(c + u) = cos c cos u - sin c sin u under the integral"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi s!"{Section04_01_12.rubiSourceSection}:4" s!"{Section04_01_12.rubiSourceFile}#4"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.12 #11 -/
def rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:11"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "n") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19039
  description := "RUBI 4.1.12 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:11" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#11"

/-- RUBI 4.1.12 #10 -/
def rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi04_01_12Rule010PowerOfLinearInCosOfBinomialInLinearSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .eq (.var "n") (.int (-2)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19103
  description := "RUBI 4.1.12 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:10" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#10"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.12 #9 -/
def rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi04_01_12Rule009PowerOfLinearInSinOfBinomialInLinearSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .eq (.var "n") (.int (-2)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19357
  description := "RUBI 4.1.12 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:9" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.12 #12 -/
def rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:12"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "n") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19679
  description := "RUBI 4.1.12 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:12" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#12"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.12 #17 -/
def rubi04_01_12Rule019PowerOfLinearInSinOfBinomialInLinearUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule019PowerOfLinearInSinOfBinomialInLinearUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  priority := 204577
  description := "RUBI 4.1.12 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:17" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#17"

/-- RUBI 4.1.12 #18 -/
def rubi04_01_12Rule020PowerOfLinearInCosOfBinomialInLinearUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule020PowerOfLinearInCosOfBinomialInLinearUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  priority := 204578
  description := "RUBI 4.1.12 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:18" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#18"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.12 #19 -/
def rubi04_01_12Rule021PowerOfLinearInSinOfBinomialInLinearUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule021PowerOfLinearInSinOfBinomialInLinearUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "u0", "u1", "n", "p"]
  conditions := [.ne (.var "u1") (.int 0)]
  priority := 204579
  description := "RUBI 4.1.12 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:19" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#19"

/-- RUBI 4.1.12 #20 -/
def rubi04_01_12Rule022PowerOfLinearInCosOfBinomialInLinearUnevaluated : CalculusRule where
  id := "integration.rubi04_01_12Rule022PowerOfLinearInCosOfBinomialInLinearUnevaluated"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "u0", "u1", "n", "p"]
  conditions := [.ne (.var "u1") (.int 0)]
  priority := 204580
  description := "RUBI 4.1.12 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:20" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#20"

end

end OSR.Rubi
