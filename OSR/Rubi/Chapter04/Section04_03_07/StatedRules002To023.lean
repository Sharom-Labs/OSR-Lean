module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.3.7 (d trig)^m (a+b (c tan)^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.3.7 #15 -/
def rubi04_03_07Rule002FunctionTimesTanPowerRewriting : CalculusRule where
  id := "integration.rubi04_03_07Rule002FunctionTimesTanPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "n"))) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["b", "e", "f", "n", "p"]
  conditions := [.nint (.var "p"),
    .int (.var "n"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 204874
  description := "RUBI 4.3.7 #15"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:15" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#15"

/-- The heads `rubi04_03_07Rule002FunctionTimesTanPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule002FunctionTimesTanPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.3.7 #16 -/
def rubi04_03_07Rule005PowerOfBinomialInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_07Rule005PowerOfBinomialInTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:16"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x")) (.var "n")))) (.var "p")) (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "c", "e", "f", "n", "p"]
  conditions := [.or (.or (.or (.int (.var "n")) (.int (.var "p"))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .or (.or (.or (.int (.var "n")) (.gt (.var "p") (.int 0))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .or (.or (.or (.int (.var "p")) (.int (.var "p"))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .or (.or (.or (.int (.var "p")) (.gt (.var "p") (.int 0))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204877
  description := "RUBI 4.3.7 #16"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:16" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#16"

/-- The heads `rubi04_03_07Rule005PowerOfBinomialInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule005PowerOfBinomialInTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.7 #17 -/
def rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x")) (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204879
  description := "RUBI 4.3.7 #17"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:17" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#17"

/-- The heads `rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.7 #18 -/
def rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "f") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204880
  description := "RUBI 4.3.7 #18"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:18" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#18"

/-- The heads `rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.7 #19 -/
def rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "f") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.int (-1)) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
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
  priority := 204881
  description := "RUBI 4.3.7 #19"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:19" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#19"

/-- The heads `rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.7 #20 -/
def rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.var "f") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "p"]
  conditions := [.nint (.var "m"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204883
  description := "RUBI 4.3.7 #20"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:20" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#20"

/-- The heads `rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.7 #21 -/
def rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.var "x")) (.pow (.var "c") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x")) (.var "n")))) (.var "p"))) (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.or (.or (.or (.int (.var "p")) (.eq (.var "n") (.int 2))) (.eq (.var "n") (.int 4))) (.int (.var "p")),
    .or (.or (.or (.int (.var "p")) (.eq (.var "n") (.int 2))) (.eq (.var "n") (.int 4))) (.rat (.var "n")),
    .or (.or (.or (.gt (.var "p") (.int 0)) (.eq (.var "n") (.int 2))) (.eq (.var "n") (.int 4))) (.int (.var "p")),
    .or (.or (.or (.gt (.var "p") (.int 0)) (.eq (.var "n") (.int 2))) (.eq (.var "n") (.int 4))) (.rat (.var "n")),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204886
  description := "RUBI 4.3.7 #21"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:21" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#21"

/-- The heads `rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.7 #22 -/
def rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:22"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.app2 .mul (.pow (.var "c") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x")) (.var "n")))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .or (.or (.or (.or (.int (.var "n")) (.int (.var "m"))) (.int (.var "p"))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .or (.or (.or (.or (.int (.var "n")) (.int (.var "m"))) (.gt (.var "p") (.int 0))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .or (.or (.or (.or (.int (.var "n")) (.gt (.var "m") (.int 0))) (.int (.var "p"))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .or (.or (.or (.or (.int (.var "n")) (.gt (.var "m") (.int 0))) (.gt (.var "p") (.int 0))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .or (.or (.or (.or (.int (.var "p")) (.int (.var "m"))) (.int (.var "p"))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .or (.or (.or (.or (.int (.var "p")) (.int (.var "m"))) (.gt (.var "p") (.int 0))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .or (.or (.or (.or (.int (.var "p")) (.gt (.var "m") (.int 0))) (.int (.var "p"))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .or (.or (.or (.or (.int (.var "p")) (.gt (.var "m") (.int 0))) (.gt (.var "p") (.int 0))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204891
  description := "RUBI 4.3.7 #22"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:22" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#22"

/-- The heads `rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.7 #23 -/
def rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x")) (.var "n"))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204892
  description := "RUBI 4.3.7 #23"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:23" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#23"

/-- The heads `rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.7 #24 -/
def rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x")) (.var "n"))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f", "m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .nint (.var "p"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204893
  description := "RUBI 4.3.7 #24"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:24" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#24"

/-- The heads `rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.7 #25 -/
def rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.pow (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "p"]
  conditions := [.nint (.var "m"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204895
  description := "RUBI 4.3.7 #25"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:25" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#25"

/-- The heads `rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
