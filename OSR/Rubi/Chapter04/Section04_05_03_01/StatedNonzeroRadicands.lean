module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.5.3.1: reductions with a square root of a + b csc(e + f x) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.3.1 #19, where a + b csc(e + f x) is not 0 -/
def rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero : CalculusRule where
  id := "integration.rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "B")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))
  independent := ["a", "b", "e", "f", "d", "n", "A", "B"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B")) (.var "n"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 205236
  description := "RUBI 4.5.3.1 #19, where a + b csc(e + f x) is not 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):19" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#19"

/-- The heads `rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero.heads : List HeadSemantics := []

/-- RUBI 4.5.3.1 #21, where a + b csc(e + f x) is not 0 -/
def rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero : CalculusRule where
  id := "integration.rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.var "B")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B")) (.var "n"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "e", "f", "d", "n", "A", "B"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 205238
  description := "RUBI 4.5.3.1 #21, where a + b csc(e + f x) is not 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):21" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#21"

/-- The heads `rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero.heads : List HeadSemantics := []

end OSR.Rubi
