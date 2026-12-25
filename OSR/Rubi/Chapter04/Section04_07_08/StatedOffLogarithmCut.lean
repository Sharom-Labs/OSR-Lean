module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.7.8: the substitution y = c x^n off the cut of ln(c x^n) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.7.8 #9, off the cut of the logarithm -/
def rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19618
  description := "RUBI 4.7.8 #9, off the cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:9" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#9"

/-- The heads `rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.8 #10, off the cut of the logarithm -/
def rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19362
  description := "RUBI 4.7.8 #10, off the cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:10" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#10"

/-- The heads `rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.8 #19, off the cut of the logarithm -/
def rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19106
  description := "RUBI 4.7.8 #19, off the cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:19" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#19"

/-- The heads `rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.8 #20, off the cut of the logarithm -/
def rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19043
  description := "RUBI 4.7.8 #20, off the cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:20" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#20"

/-- The heads `rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.8 #27, off the cut of the logarithm -/
def rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:27"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .tan (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .tan (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19684
  description := "RUBI 4.7.8 #27, off the cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:27" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#27"

/-- The heads `rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.8 #28, off the cut of the logarithm -/
def rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:28"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cot (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cot (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19619
  description := "RUBI 4.7.8 #28, off the cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:28" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#28"

/-- The heads `rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.8 #31, off the cut of the logarithm -/
def rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .tan (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .tan (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19363
  description := "RUBI 4.7.8 #31, off the cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:31" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#31"

/-- The heads `rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.8 #32, off the cut of the logarithm -/
def rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cot (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cot (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["e", "m", "d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 205755
  description := "RUBI 4.7.8 #32, off the cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:32" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#32"

/-- The heads `rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.8 #37, off the cut of the logarithm -/
def rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:37"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19044
  description := "RUBI 4.7.8 #37, off the cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:37" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#37"

/-- The heads `rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.8 #38, off the cut of the logarithm -/
def rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:38"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19685
  description := "RUBI 4.7.8 #38, off the cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:38" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#38"

/-- The heads `rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.8 #43, off the cut of the logarithm -/
def rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:43"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 19620
  description := "RUBI 4.7.8 #43, off the cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:43" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#43"

/-- The heads `rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.8 #44, off the cut of the logarithm -/
def rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:44"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))]
  independent := ["e", "m", "d", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 205767
  description := "RUBI 4.7.8 #44, off the cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:44" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#44"

/-- The heads `rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
