module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.7 (d trig)^m (a+b (c sin)^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.7 #35 -/
def rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:35"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p"))) (.pow (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.var "p"))) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .add (.var "A") (.app2 .mul (.app2 .mul (.app2 .add (.var "A") (.var "B")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "p", "A", "B"]
  conditions := [.nint (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "B") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 204379
  description := "RUBI 4.1.7 #35"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:35" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#35"

/-- The heads `rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #36 -/
def rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:36"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 204386
  description := "RUBI 4.1.7 #36"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:36" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#36"

/-- The heads `rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #37 -/
def rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:37"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .root (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int 2))) (.pow (.app2 .mul (.var "f") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "p"]
  conditions := [.nint (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 204390
  description := "RUBI 4.1.7 #37"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:37" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#37"

/-- The heads `rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #38 -/
def rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:38"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204391
  description := "RUBI 4.1.7 #38"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:38" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#38"

/-- The heads `rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #39 -/
def rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:39"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "m") (.int 1))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 204392
  description := "RUBI 4.1.7 #39"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:39" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#39"

/-- The heads `rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #40 -/
def rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:40"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "m") (.int 1))) (.app2 .root (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int 2))) (.pow (.app2 .mul (.var "f") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .nint (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 204393
  description := "RUBI 4.1.7 #40"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:40" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#40"

/-- The heads `rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #41 -/
def rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:41"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "d") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.var "f") (.pow (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "p"]
  conditions := [.nint (.var "m"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))]
  priority := 204394
  description := "RUBI 4.1.7 #41"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:41" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#41"

/-- The heads `rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #42 -/
def rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:42"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204395
  description := "RUBI 4.1.7 #42"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:42" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#42"

/-- The heads `rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #43 -/
def rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:43"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204396
  description := "RUBI 4.1.7 #43"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:43" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#43"

/-- The heads `rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #44 -/
def rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:44"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .root (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int 2))) (.pow (.app2 .mul (.var "f") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .nint (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 204397
  description := "RUBI 4.1.7 #44"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:44" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#44"

/-- The heads `rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #45 -/
def rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:45"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "d") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.var "f") (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "p"]
  conditions := [.nint (.var "m"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))]
  priority := 204398
  description := "RUBI 4.1.7 #45"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:45" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#45"

/-- The heads `rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #46 -/
def rubi04_01_07Rule026TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule026TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:46"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x"))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204399
  description := "RUBI 4.1.7 #46"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:46" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#46"

/-- The heads `rubi04_01_07Rule026TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule026TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #47 -/
def rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:47"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204400
  description := "RUBI 4.1.7 #47"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:47" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#47"

/-- The heads `rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #48 -/
def rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:48"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "m") (.int 1))) (.app2 .root (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int 2))) (.pow (.app2 .mul (.var "f") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .nint (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 204401
  description := "RUBI 4.1.7 #48"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:48" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#48"

/-- The heads `rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #49 -/
def rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:49"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "p"]
  conditions := [.nint (.var "m"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204402
  description := "RUBI 4.1.7 #49"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:49" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#49"

/-- The heads `rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #50 -/
def rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:50"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "d", "n", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204403
  description := "RUBI 4.1.7 #50"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:50" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#50"

/-- The heads `rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #51 -/
def rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:51"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "c") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["c", "e", "f", "m", "n", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204404
  description := "RUBI 4.1.7 #51"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:51" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#51"

/-- The heads `rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #52 -/
def rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:52"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "n") (.int 1))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "n", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204405
  description := "RUBI 4.1.7 #52"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:52" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#52"

/-- The heads `rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #53 -/
def rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:53"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .root (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int 2))) (.pow (.app2 .mul (.var "f") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "d", "n", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204406
  description := "RUBI 4.1.7 #53"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:53" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#53"

/-- The heads `rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #54 -/
def rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:54"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "c") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.int 1)))) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.var "f") (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["c", "e", "f", "m", "d", "n", "a", "b", "p"]
  conditions := [.nint (.var "m"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))]
  priority := 204407
  description := "RUBI 4.1.7 #54"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:54" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#54"

/-- The heads `rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #55 -/
def rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:55"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204410
  description := "RUBI 4.1.7 #55"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:55" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#55"

/-- The heads `rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule037TanPowerTimesSinPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #56 -/
def rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:56"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "m") (.int 1))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.var "c") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "n"))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "b", "c", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204411
  description := "RUBI 4.1.7 #56"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:56" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#56"

/-- The heads `rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #57 -/
def rubi04_01_07Rule039FunctionTimesSinPowerRewriting : CalculusRule where
  id := "integration.rubi04_01_07Rule039FunctionTimesSinPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "n"))) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["b", "e", "f", "n", "p"]
  conditions := [.nint (.var "p"),
    .int (.var "n"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 204412
  description := "RUBI 4.1.7 #57"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:57" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#57"

/-- The heads `rubi04_01_07Rule039FunctionTimesSinPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule039FunctionTimesSinPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #58 -/
def rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:58"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 4))) (.pow (.var "x") (.int 4)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "p"]
  conditions := [.int (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 204414
  description := "RUBI 4.1.7 #58"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:58" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#58"

/-- The heads `rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #59 -/
def rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:59"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))) (.pow (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 4))) (.pow (.var "x") (.int 4)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "p"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 204415
  description := "RUBI 4.1.7 #59"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:59" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#59"

/-- The heads `rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #60 -/
def rubi04_01_07Rule046PowerOfBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule046PowerOfBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:60"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "n"))) (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1)))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "n", "p"]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 204417
  description := "RUBI 4.1.7 #60"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:60" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#60"

/-- The heads `rubi04_01_07Rule046PowerOfBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule046PowerOfBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #61 -/
def rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:61"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 4))) (.pow (.var "x") (.int 4)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204420
  description := "RUBI 4.1.7 #61"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:61" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#61"

/-- The heads `rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #62 -/
def rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:62"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204421
  description := "RUBI 4.1.7 #62"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:62" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#62"

/-- The heads `rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #63 -/
def rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:63"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "m") (.int 1))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 4))) (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 204422
  description := "RUBI 4.1.7 #63"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:63" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#63"

/-- The heads `rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #64 -/
def rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:64"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "m") (.int 1))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "n"))) (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 204423
  description := "RUBI 4.1.7 #64"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:64" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#64"

/-- The heads `rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #65 -/
def rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:65"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))) (.pow (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.int 2))) (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 4))) (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 204424
  description := "RUBI 4.1.7 #65"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:65" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#65"

/-- The heads `rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #66 -/
def rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:66"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.var "c") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "n")))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .or (.or (.or (.eq (.var "n") (.int 4)) (.gt (.var "m") (.int 0))) (.int (.var "p"))) (.int (.var "m")),
    .or (.or (.or (.eq (.var "n") (.int 4)) (.gt (.var "m") (.int 0))) (.int (.var "p"))) (.int (.var "p")),
    .or (.or (.or (.eq (.var "n") (.int 4)) (.gt (.var "m") (.int 0))) (.gt (.var "p") (.int 0))) (.int (.var "m")),
    .or (.or (.or (.eq (.var "n") (.int 4)) (.gt (.var "m") (.int 0))) (.gt (.var "p") (.int 0))) (.int (.var "p")),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204428
  description := "RUBI 4.1.7 #66"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:66" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#66"

/-- The heads `rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #67 -/
def rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:67"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 4))) (.pow (.var "x") (.int 4)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204429
  description := "RUBI 4.1.7 #67"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:67" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#67"

/-- The heads `rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #68 -/
def rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:68"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "n"))) (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204430
  description := "RUBI 4.1.7 #68"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:68" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#68"

/-- The heads `rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #69 -/
def rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:69"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204434
  description := "RUBI 4.1.7 #69"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:69" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#69"

/-- The heads `rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule064TanPowerTimesPowerOfBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #70 -/
def rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:70"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "m") (.int 1))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.var "c") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204435
  description := "RUBI 4.1.7 #70"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:70" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#70"

/-- The heads `rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #71 -/
def rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:71"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 4))) (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204436
  description := "RUBI 4.1.7 #71"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:71" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#71"

/-- The heads `rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #72 -/
def rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:72"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))) (.pow (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.int 2))) (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 4))) (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204437
  description := "RUBI 4.1.7 #72"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:72" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#72"

/-- The heads `rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #73 -/
def rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitution : CalculusRule where
  id := "integration.rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:73"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "m") (.int 1))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "n"))) (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1)))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204438
  description := "RUBI 4.1.7 #73"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:73" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#73"

/-- The heads `rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #73 with the constant factor `ff` inside the power. -/
def rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected : CalculusRule where
  id := "integration.rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:73"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "n"))) (.pow (.var "x") (.var "n"))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1)))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204438
  description := "RUBI 4.1.7 #73"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:73" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#73"

/-- The heads `rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected.heads : List HeadSemantics := rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitution.heads

end

end OSR.Rubi
