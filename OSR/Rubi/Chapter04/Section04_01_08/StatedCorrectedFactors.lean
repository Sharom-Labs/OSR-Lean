module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section

/-! # Rubi section 4.1.8: corrected substitution rules -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.8 #1, with the factor (f x)^p -/
def rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected : CalculusRule where
  id := "integration.rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "p")))) (.app2 .mul (.var "c") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "q")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "f" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))))))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))))) (.var "n")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "n") (.var "q")) (.pow (.int 2) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "p", "c", "q", "n"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))),
    .int (.var "n"),
    .ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 204448
  description := "RUBI 4.1.8 #1, with the factor (f x)^p"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n:1" "4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n.m#1"

/-- The heads `rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitutionCorrected.heads : List HeadSemantics := []

/-- RUBI 4.1.8 #2, with the factor (f x)^p -/
def rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected : CalculusRule where
  id := "integration.rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "p")))) (.app2 .mul (.var "c") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "q")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))))))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))))) (.var "n")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "n") (.var "q")) (.pow (.int 2) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "p", "c", "q", "n"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))),
    .int (.var "n"),
    .ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 204449
  description := "RUBI 4.1.8 #2, with the factor (f x)^p"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n:2" "4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n.m#2"

/-- The heads `rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitutionCorrected.heads : List HeadSemantics := []

end OSR.Rubi
