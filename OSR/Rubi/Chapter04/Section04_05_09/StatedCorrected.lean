module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section

/-! # Rubi section 4.5.9: corrected substitution rules -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.9 #19, with the term c -/
def rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected : CalculusRule where
  id := "integration.rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "f" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n")))) (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.pow (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.var "n"),
    .int (.var "p"),
    .ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 205380
  description := "RUBI 4.5.9 #19, with the term c"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:19" "4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p.m#19"

/-- The heads `rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_05_09Rule007SinPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.heads : List HeadSemantics := []

/-- RUBI 4.5.9 #20, with the term c -/
def rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected : CalculusRule where
  id := "integration.rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n")))) (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.pow (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.var "n"),
    .int (.var "p"),
    .ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 205381
  description := "RUBI 4.5.9 #20, with the term c"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:20" "4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p.m#20"

/-- The heads `rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_05_09Rule008CosPowerTimesPowerOfTrinomialInCscSubstitutionCorrected.heads : List HeadSemantics := []

/-- RUBI 4.5.9 #23, with a for the last coefficient -/
def rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected : CalculusRule where
  id := "integration.rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n")))) (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.var "n"),
    .int (.var "p"),
    .ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 205390
  description := "RUBI 4.5.9 #23, with a for the last coefficient"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:23" "4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p.m#23"

/-- The heads `rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_05_09Rule017TanPowerTimesPowerOfTrinomialInSecSubstitutionCorrected.heads : List HeadSemantics := []

/-- RUBI 4.5.9 #24, with a for the last coefficient, and csc -/
def rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected : CalculusRule where
  id := "integration.rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "e") (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n")))) (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "f" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.var "n"),
    .int (.var "p"),
    .ne (.fn "f" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 205391
  description := "RUBI 4.5.9 #24, with a for the last coefficient, and csc"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:24" "4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p.m#24"

/-- The heads `rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected` uses, with their registered meanings. -/
noncomputable def rubi04_05_09Rule018CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.heads : List HeadSemantics := []

end OSR.Rubi
