module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.3.9 #27 -/
def rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "g" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204906
  description := "RUBI 4.3.9 #27"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:27" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#27"

/-- The heads `rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_09Rule009SinPowerTimesPowerOfTrinomialInTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.9 #28 -/
def rubi04_03_09Rule010CosPowerTimesPowerOfSumOfCotAndTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_09Rule010CosPowerTimesPowerOfSumOfCotAndTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204907
  description := "RUBI 4.3.9 #28"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:28" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#28"

/-- The heads `rubi04_03_09Rule010CosPowerTimesPowerOfSumOfCotAndTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_09Rule010CosPowerTimesPowerOfSumOfCotAndTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.9 #29 -/
def rubi04_03_09Rule013CosPowerTimesPowerOfTrinomialInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_09Rule013CosPowerTimesPowerOfTrinomialInTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:29"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.var "n")))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204910
  description := "RUBI 4.3.9 #29"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:29" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#29"

/-- The heads `rubi04_03_09Rule013CosPowerTimesPowerOfTrinomialInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_09Rule013CosPowerTimesPowerOfTrinomialInTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.9 #30 -/
def rubi04_03_09Rule014SinPowerTimesPowerOfTrinomialInCotSubstitution : CalculusRule where
  id := "integration.rubi04_03_09Rule014SinPowerTimesPowerOfTrinomialInCotSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:30"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "g" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.var "n")))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204911
  description := "RUBI 4.3.9 #30"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:30" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#30"

/-- The heads `rubi04_03_09Rule014SinPowerTimesPowerOfTrinomialInCotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_09Rule014SinPowerTimesPowerOfTrinomialInCotSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.9 #31 -/
def rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")) (.var "p")))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n")))) (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204922
  description := "RUBI 4.3.9 #31"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:31" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#31"

/-- The heads `rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_09Rule025CotPowerTimesPowerOfTrinomialInTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.9 #32 -/
def rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitution : CalculusRule where
  id := "integration.rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "g" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")) (.var "p")))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n")))) (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204923
  description := "RUBI 4.3.9 #32"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:32" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#32"

/-- The heads `rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_09Rule026TanPowerTimesPowerOfTrinomialInCotSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
