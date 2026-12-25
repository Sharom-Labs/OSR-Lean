module

public import OSR.Core.Calculus
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Toolkit.LinearSplitRules
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.8: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology

def Section04_07_08.rubiSourceSection : String := "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p"

abbrev Section04_07_08.sineExpression (e : Expr) : Expr := .app1 .sin e

abbrev Section04_07_08.cosineExpression (e : Expr) : Expr := .app1 .cos e

/-- `d (a + b log(c x^n))`. -/
abbrev Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN : Expr := Toolkit.productExpression (variableExpression "d") aPlusBTimesLogarithmOfCTimesXPowerN

/-- `b^2 d^2 n^2 + 1`. -/
abbrev Section04_07_08.bSquaredDSquaredNSquaredPlusOne : Expr := Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.squareExpression (variableExpression "b")) (Toolkit.squareExpression (variableExpression "d"))) (Toolkit.squareExpression (variableExpression "n"))) (.int 1)

/-- `Int[Sin[d (a + b Log[c x^n])], x] := x Sin[…]/(b^2 d^2 n^2 + 1)
- b d n x Cos[…]/(b^2 d^2 n^2 + 1)` for `b^2 d^2 n^2 + 1 ≠ 0`. -/
def rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm"; legacyId := some s!"{Section04_07_08.rubiSourceSection}:1"; shape := .antideriv
  x := "x"; body := Section04_07_08.sineExpression Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN
  result := Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression Toolkit.variableX (Section04_07_08.sineExpression Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN)) (reciprocalExpression Section04_07_08.bSquaredDSquaredNSquaredPlusOne))
    (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (variableExpression "b")) (variableExpression "d")) (variableExpression "n")) Toolkit.variableX) (Section04_07_08.cosineExpression Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN))
      (reciprocalExpression Section04_07_08.bSquaredDSquaredNSquaredPlusOne))
  independent := ["a", "b", "c", "d", "n"]; conditions := [.ne Section04_07_08.bSquaredDSquaredNSquaredPlusOne (.int 0)]; priority := 100
  description := "Antiderivative of sin(d (a + b log(c x^n)))"
  provenance := provenanceFromIntegrationRulesAndRubi s!"{Section04_07_08.rubiSourceSection}:1" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#1"

/-- `Int[Cos[d (a + b Log[c x^n])], x] := x Cos[…]/(b^2 d^2 n^2 + 1)
+ b d n x Sin[…]/(b^2 d^2 n^2 + 1)` for `b^2 d^2 n^2 + 1 ≠ 0`. -/
def rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm"; legacyId := some s!"{Section04_07_08.rubiSourceSection}:2"; shape := .antideriv
  x := "x"; body := Section04_07_08.cosineExpression Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN
  result := Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression Toolkit.variableX (Section04_07_08.cosineExpression Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN)) (reciprocalExpression Section04_07_08.bSquaredDSquaredNSquaredPlusOne))
    (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (variableExpression "b") (variableExpression "d")) (variableExpression "n")) Toolkit.variableX) (Section04_07_08.sineExpression Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN)) (reciprocalExpression Section04_07_08.bSquaredDSquaredNSquaredPlusOne))
  independent := ["a", "b", "c", "d", "n"]; conditions := [.ne Section04_07_08.bSquaredDSquaredNSquaredPlusOne (.int 0)]; priority := 110
  description := "Antiderivative of cos(d (a + b log(c x^n)))"
  provenance := provenanceFromIntegrationRulesAndRubi s!"{Section04_07_08.rubiSourceSection}:2" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#2"

/-- `(e x)^(m+1)`. -/
abbrev Section04_07_08.eTimesXPowerMPlusOne : Expr := .pow (Toolkit.productExpression (variableExpression "e") Toolkit.variableX) (exponentPlusOne "m")

/-- `b^2 d^2 e n^2 + e (m+1)^2`. -/
abbrev Section04_07_08.denominatorOfPowerTimesTrigOfLog : Expr :=
  Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.squareExpression (variableExpression "b")) (Toolkit.squareExpression (variableExpression "d"))) (variableExpression "e")) (Toolkit.squareExpression (variableExpression "n"))) (Toolkit.productExpression (variableExpression "e") (Toolkit.squareExpression (exponentPlusOne "m")))

/-- `b^2 d^2 n^2 + (m+1)^2 ≠ 0`. -/
abbrev Section04_07_08.conditionDenominatorOfPowerTimesTrigOfLogIsNonzero : Condition :=
  .ne (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.squareExpression (variableExpression "b")) (Toolkit.squareExpression (variableExpression "d"))) (Toolkit.squareExpression (variableExpression "n"))) (Toolkit.squareExpression (exponentPlusOne "m"))) (.int 0)

/-- `Int[(e x)^m Sin[d (a + b Log[c x^n])], x]`. -/
def rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm"; legacyId := some s!"{Section04_07_08.rubiSourceSection}:11"; shape := .antideriv
  x := "x"; body := Toolkit.productExpression (.pow (Toolkit.productExpression (variableExpression "e") Toolkit.variableX) (variableExpression "m")) (Section04_07_08.sineExpression Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN)
  result := Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (exponentPlusOne "m") Section04_07_08.eTimesXPowerMPlusOne) (Section04_07_08.sineExpression Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN)) (reciprocalExpression Section04_07_08.denominatorOfPowerTimesTrigOfLog))
    (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (variableExpression "b")) (variableExpression "d")) (variableExpression "n")) Section04_07_08.eTimesXPowerMPlusOne) (Section04_07_08.cosineExpression Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN))
      (reciprocalExpression Section04_07_08.denominatorOfPowerTimesTrigOfLog))
  independent := ["a", "b", "c", "d", "e", "m", "n"]; conditions := [Section04_07_08.conditionDenominatorOfPowerTimesTrigOfLogIsNonzero,
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]; priority := 120
  description := "Antiderivative of (e x)^m sin(d (a + b log(c x^n)))"
  provenance := provenanceFromIntegrationRulesAndRubi s!"{Section04_07_08.rubiSourceSection}:11" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#11"

/-- `Int[(e x)^m Cos[d (a + b Log[c x^n])], x]`. -/
def rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm : CalculusRule where
  id := "integration.rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm"; legacyId := some s!"{Section04_07_08.rubiSourceSection}:12"; shape := .antideriv
  x := "x"; body := Toolkit.productExpression (.pow (Toolkit.productExpression (variableExpression "e") Toolkit.variableX) (variableExpression "m")) (Section04_07_08.cosineExpression Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN)
  result := Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (exponentPlusOne "m") Section04_07_08.eTimesXPowerMPlusOne) (Section04_07_08.cosineExpression Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN)) (reciprocalExpression Section04_07_08.denominatorOfPowerTimesTrigOfLog))
    (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (variableExpression "b") (variableExpression "d")) (variableExpression "n")) Section04_07_08.eTimesXPowerMPlusOne) (Section04_07_08.sineExpression Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN)) (reciprocalExpression Section04_07_08.denominatorOfPowerTimesTrigOfLog))
  independent := ["a", "b", "c", "d", "e", "m", "n"]; conditions := [Section04_07_08.conditionDenominatorOfPowerTimesTrigOfLogIsNonzero,
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]; priority := 130
  description := "Antiderivative of (e x)^m cos(d (a + b log(c x^n)))"
  provenance := provenanceFromIntegrationRulesAndRubi s!"{Section04_07_08.rubiSourceSection}:12" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#12"

end

section
open OSR OSR.Calculus Filter Topology

def Section04_07_08.rubiSourceSectionOfReductionRules : String := "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p"

/-- `Int[Sin[a x Log[b x]] Log[b x], x] := -Cos[a x Log[b x]]/a - Int[Sin[a x Log[b x]], x]`. -/
def rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction : CalculusRule where
  id := "integration.rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction"; legacyId := some s!"{Section04_07_08.rubiSourceSectionOfReductionRules}:45"
  shape := .antiderivRec; x := "x"
  body := Toolkit.productExpression (Toolkit.sineExpression Toolkit.axTimesLogarithmOfBx) (Toolkit.logarithmExpression (Toolkit.productExpression (Toolkit.variableExpression "b") Toolkit.variableX))
  result := Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (Toolkit.cosineExpression Toolkit.axTimesLogarithmOfBx)) (Toolkit.reciprocalExpression (Toolkit.variableExpression "a"))) (Toolkit.negativeExpression (Toolkit.variableExpression "I1"))
  integrals := [("I1", Toolkit.sineExpression Toolkit.axTimesLogarithmOfBx)]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b"]; priority := 220
  description := "Antiderivative of sin(a x log(b x)) log(b x)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi s!"{Section04_07_08.rubiSourceSectionOfReductionRules}:45" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#45"

/-- `Int[Cos[a x Log[b x]] Log[b x], x] := Sin[a x Log[b x]]/a - Int[Cos[a x Log[b x]], x]`. -/
def rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction : CalculusRule where
  id := "integration.rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction"; legacyId := some s!"{Section04_07_08.rubiSourceSectionOfReductionRules}:46"
  shape := .antiderivRec; x := "x"
  body := Toolkit.productExpression (Toolkit.cosineExpression Toolkit.axTimesLogarithmOfBx) (Toolkit.logarithmExpression (Toolkit.productExpression (Toolkit.variableExpression "b") Toolkit.variableX))
  result := Toolkit.sumExpression (Toolkit.productExpression (Toolkit.sineExpression Toolkit.axTimesLogarithmOfBx) (Toolkit.reciprocalExpression (Toolkit.variableExpression "a"))) (Toolkit.negativeExpression (Toolkit.variableExpression "I1"))
  integrals := [("I1", Toolkit.cosineExpression Toolkit.axTimesLogarithmOfBx)]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b"]; priority := 230
  description := "Antiderivative of cos(a x log(b x)) log(b x)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi s!"{Section04_07_08.rubiSourceSectionOfReductionRules}:46" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#46"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.8 #47 -/
def rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction : CalculusRule where
  id := "integration.rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReduction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 3510
  description := "RUBI 4.7.8 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:47" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#47"

/-- RUBI 4.7.8 #48 -/
def rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction : CalculusRule where
  id := "integration.rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReduction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .sin (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 3520
  description := "RUBI 4.7.8 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:48" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#48"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.8 #20 -/
def rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.or (.ne (.var "c") (.int 1)) (.ne (.var "n") (.int 1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19043
  description := "RUBI 4.7.8 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:20" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#20"

/-- RUBI 4.7.8 #37 -/
def rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:37"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.or (.ne (.var "c") (.int 1)) (.ne (.var "n") (.int 1)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19044
  description := "RUBI 4.7.8 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:37" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#37"

/-- RUBI 4.7.8 #19 -/
def rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.or (.ne (.var "c") (.int 1)) (.ne (.var "n") (.int 1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19106
  description := "RUBI 4.7.8 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:19" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#19"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.8 #10 -/
def rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.or (.ne (.var "c") (.int 1)) (.ne (.var "n") (.int 1)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19362
  description := "RUBI 4.7.8 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:10" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#10"

/-- RUBI 4.7.8 #31 -/
def rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .tan (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .tan (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.or (.ne (.var "c") (.int 1)) (.ne (.var "n") (.int 1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19363
  description := "RUBI 4.7.8 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:31" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#31"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.8 #9 -/
def rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.or (.ne (.var "c") (.int 1)) (.ne (.var "n") (.int 1)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19618
  description := "RUBI 4.7.8 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:9" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#9"

/-- RUBI 4.7.8 #28 -/
def rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:28"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cot (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cot (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.or (.ne (.var "c") (.int 1)) (.ne (.var "n") (.int 1)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19619
  description := "RUBI 4.7.8 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:28" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#28"

/-- RUBI 4.7.8 #43 -/
def rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:43"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.or (.ne (.var "c") (.int 1)) (.ne (.var "n") (.int 1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19620
  description := "RUBI 4.7.8 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:43" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#43"

/-- RUBI 4.7.8 #27 -/
def rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:27"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .tan (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .tan (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.or (.ne (.var "c") (.int 1)) (.ne (.var "n") (.int 1)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19684
  description := "RUBI 4.7.8 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:27" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#27"

/-- RUBI 4.7.8 #38 -/
def rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:38"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.or (.ne (.var "c") (.int 1)) (.ne (.var "n") (.int 1)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19685
  description := "RUBI 4.7.8 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:38" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#38"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.7.8 #13 -/
def rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 1160
  description := "RUBI 4.7.8 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:13" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#13"

/-- RUBI 4.7.8 #14 -/
def rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 1170
  description := "RUBI 4.7.8 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:14" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#14"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- Reduce sin(d (a + b log(c x^n)))^p -/
def rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "p")) (.var "x")) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int 0)]
  priority := 2470
  description := "Reduce sin(d (a + b log(c x^n)))^p"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:3" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#3"

/-- Reduce cos(d (a + b log(c x^n)))^p -/
def rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction : CalculusRule where
  id := "integration.rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.var "x")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int 0)]
  priority := 2480
  description := "Reduce cos(d (a + b log(c x^n)))^p"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:4" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#4"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.7.8 #5 -/
def rubi04_07_08Rule005PowerOfSinOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule005PowerOfSinOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.pow (.var "b") (.var "p"))) (.pow (.var "d") (.var "p"))) (.pow (.var "p") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "d") (.int 2))) (.var "p"))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.pow (.var "p") (.int (-1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")))) (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.var "p") (.int (-1))))))) (.var "p")))]
  independent := ["d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205728
  description := "RUBI 4.7.8 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:5" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#5"

/-- RUBI 4.7.8 #6 -/
def rubi04_07_08Rule006PowerOfCosOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule006PowerOfCosOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.int 2) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "d") (.int 2))) (.var "p"))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.pow (.var "p") (.int (-1)))))) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.var "d") (.int 2))) (.var "p"))) (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.var "p") (.int (-1))))))) (.var "p")))]
  independent := ["d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205729
  description := "RUBI 4.7.8 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:6" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#6"

/-- RUBI 4.7.8 #15 -/
def rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "m") (.int 1)) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.pow (.var "b") (.var "p"))) (.pow (.var "d") (.var "p"))) (.pow (.var "p") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.var "p") (.int (-1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))))) (.pow (.var "x") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "p") (.int (-1))))))) (.var "p"))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205738
  description := "RUBI 4.7.8 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:15" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#15"

/-- RUBI 4.7.8 #16 -/
def rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.int 2) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.var "p") (.int (-1)))))) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))) (.pow (.var "x") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "p") (.int (-1))))))) (.var "p"))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205739
  description := "RUBI 4.7.8 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:16" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#16"

/-- RUBI 4.7.8 #32 -/
def rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cot (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cot (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["e", "m", "d", "a", "b", "c", "n", "p"]
  conditions := [.or (.ne (.var "c") (.int 1)) (.ne (.var "n") (.int 1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205755
  description := "RUBI 4.7.8 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:32" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#32"

/-- RUBI 4.7.8 #44 -/
def rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:44"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["e", "m", "d", "a", "b", "c", "n", "p"]
  conditions := [.or (.ne (.var "c") (.int 1)) (.ne (.var "n") (.int 1)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205767
  description := "RUBI 4.7.8 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:44" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#44"

end

end OSR.Rubi
