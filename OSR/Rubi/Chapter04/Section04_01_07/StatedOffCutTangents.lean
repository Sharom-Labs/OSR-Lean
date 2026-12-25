module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section

/-! # Rubi section 4.1.7: tangent substitutions and factors, off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.7 #59, off the branch cut of the new base -/
def rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:59"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))) (.pow (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 4))) (.pow (.var "x") (.int 4)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "p"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4))))]
  priority := 204415
  description := "RUBI 4.1.7 #59, off the branch cut of the new base"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:59" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#59"

/-- The heads `rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #65, off the branch cut of the new base -/
def rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:65"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))) (.pow (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.int 2))) (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 4))) (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.int 2))) (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4))))]
  priority := 204424
  description := "RUBI 4.1.7 #65, off the branch cut of the new base"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:65" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#65"

/-- The heads `rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #72, off the branch cut of the new base -/
def rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:72"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))) (.pow (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.int 2))) (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "d") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 4))) (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.int 2))) (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4))))]
  priority := 204437
  description := "RUBI 4.1.7 #72, off the branch cut of the new base"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:72" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#72"

/-- The heads `rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.7 #35, off the branch cut of the new base -/
def rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:35"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p"))) (.pow (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.var "p"))) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .add (.var "A") (.app2 .mul (.app2 .mul (.app2 .add (.var "A") (.var "B")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "p", "A", "B"]
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "a") (.var "b")) (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))),
    (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))]
  priority := 204379
  description := "RUBI 4.1.7 #35, off the branch cut of the new base"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:35" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#35"

/-- The heads `rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
