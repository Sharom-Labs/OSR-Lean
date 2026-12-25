module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.7.4: reduction formulas with powers of a sine of twice the angle, with corrected conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.7.4 #32, with m + p = 1 -/
def rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected : CalculusRule where
  id := "integration.rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:32"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1))) (.int (-1))))
  independent := ["e", "a", "b", "m", "f", "n", "g", "c", "d", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2),
    .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)]
  priority := 205536
  description := "RUBI 4.7.4 #32, with m + p = 1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:32" "4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n.m#32"

/-- The heads `rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected.heads : List HeadSemantics := []

/-- RUBI 4.7.4 #33, with m + p = 1 -/
def rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected : CalculusRule where
  id := "integration.rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:33"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "f") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "e") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1))) (.int (-1))))
  independent := ["e", "a", "b", "m", "f", "n", "g", "c", "d", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2),
    .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)]
  priority := 205537
  description := "RUBI 4.7.4 #33, with m + p = 1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:33" "4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n.m#33"

/-- The heads `rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_07_04Rule035TwoSinPowersTimesCosPowerClosedFormCorrected.heads : List HeadSemantics := []

end OSR.Rubi
