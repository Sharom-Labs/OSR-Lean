module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.8 trig^m (a+b cos^p+c sin^q)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.8 #1 -/
def rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "p")))) (.app2 .mul (.var "c") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "q")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "f" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.pow (.int 2) (.int (-1)))))))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))))) (.var "n")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "n") (.var "q")) (.pow (.int 2) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "p", "c", "q", "n"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))),
    .int (.var "n"),
    .gt (.var "p") (.int 0),
    .ge (.var "q") (.var "p"),
    .ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204448
  description := "RUBI 4.1.8 #1"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n:1" "4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n.m#1"

/-- The heads `rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_08Rule001SinPowerTimesPowerOfSumOfCosAndSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.8 #2 -/
def rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitution : CalculusRule where
  id := "integration.rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "p")))) (.app2 .mul (.var "c") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "q")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.pow (.int 2) (.int (-1)))))))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))))) (.var "n")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "n") (.var "q")) (.pow (.int 2) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "p", "c", "q", "n"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))),
    .int (.var "n"),
    .gt (.var "p") (.int 0),
    .ge (.var "q") (.var "p"),
    .ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204449
  description := "RUBI 4.1.8 #2"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n:2" "4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n.m#2"

/-- The heads `rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_08Rule002CosPowerTimesPowerOfSumOfSinAndCosSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.8 #3 -/
def rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n:3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "p")))) (.app2 .mul (.var "c") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "q")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "f" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.var "p"))) (.pow (.var "x") (.var "p")))) (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "q")) (.pow (.int 2) (.int (-1)))))))) (.var "n")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "p", "c", "q", "n"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))),
    .int (.var "n"),
    .gt (.var "q") (.int 0),
    .gt (.var "p") (.var "q"),
    .ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204450
  description := "RUBI 4.1.8 #3"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n:3" "4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n.m#3"

/-- The heads `rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.8 #4 -/
def rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution : CalculusRule where
  id := "integration.rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "p")))) (.app2 .mul (.var "c") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "q")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.var "p"))) (.pow (.var "x") (.var "p")))) (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "q")) (.pow (.int 2) (.int (-1)))))))) (.var "n")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "p", "c", "q", "n"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1)))),
    .int (.var "n"),
    .gt (.var "q") (.int 0),
    .gt (.var "p") (.var "q"),
    .ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204451
  description := "RUBI 4.1.8 #4"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n:4" "4 Trig functions/4.1 Sine/4.1.8 trig^m (a+b cos^p+c sin^q)^n.m#4"

/-- The heads `rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
