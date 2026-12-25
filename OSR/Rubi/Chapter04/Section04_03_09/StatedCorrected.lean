module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section

/-! # Rubi section 4.3.9: corrected substitution rules -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.9 #28, with cot -/
def rubi04_03_09Rule010CosPowerTimesPowerOfSumOfCotAndTanSubstitutionCorrected : CalculusRule where
  id := "integration.rubi04_03_09Rule010CosPowerTimesPowerOfSumOfCotAndTanSubstitutionCorrected"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 204907
  description := "RUBI 4.3.9 #28, with cot"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:28" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#28"

/-- The heads `rubi04_03_09Rule010CosPowerTimesPowerOfSumOfCotAndTanSubstitutionCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_03_09Rule010CosPowerTimesPowerOfSumOfCotAndTanSubstitutionCorrected.heads : List HeadSemantics := []

/-- RUBI 4.3.9 #29, with g x -/
def rubi04_03_09Rule013CosPowerTimesPowerOfTrinomialInTanSubstitutionCorrected : CalculusRule where
  id := "integration.rubi04_03_09Rule013CosPowerTimesPowerOfTrinomialInTanSubstitutionCorrected"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:29"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")))) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.var "n")))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 204910
  description := "RUBI 4.3.9 #29, with g x"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:29" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#29"

/-- The heads `rubi04_03_09Rule013CosPowerTimesPowerOfTrinomialInTanSubstitutionCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_03_09Rule013CosPowerTimesPowerOfTrinomialInTanSubstitutionCorrected.heads : List HeadSemantics := []

/-- RUBI 4.3.9 #30, with g x -/
def rubi04_03_09Rule014SinPowerTimesPowerOfTrinomialInCotSubstitutionCorrected : CalculusRule where
  id := "integration.rubi04_03_09Rule014SinPowerTimesPowerOfTrinomialInCotSubstitutionCorrected"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:30"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "g" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")))) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.var "n")))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 204911
  description := "RUBI 4.3.9 #30, with g x"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:30" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#30"

/-- The heads `rubi04_03_09Rule014SinPowerTimesPowerOfTrinomialInCotSubstitutionCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_03_09Rule014SinPowerTimesPowerOfTrinomialInCotSubstitutionCorrected.heads : List HeadSemantics := []

end OSR.Rubi
