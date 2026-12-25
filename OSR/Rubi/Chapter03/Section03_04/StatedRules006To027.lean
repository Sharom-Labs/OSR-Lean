module

public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.4 u (a+b log(c (d+e x^m)^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.4 #31 -/
def rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:31"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q"))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n"))))) (.var "p")))))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203684
  description := "RUBI 3.4 #31"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:31" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#31"

/-- The heads `rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 3.4 #32 -/
def rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n"))))) (.var "p")))))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["m", "a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203691
  description := "RUBI 3.4 #32"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:32" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#32"

/-- The heads `rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 3.4 #34 -/
def rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts : CalculusRule where
  id := "integration.rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:34"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "I1") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "f", "g"]
  conditions := [.int (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))]
  priority := 203703
  description := "RUBI 3.4 #34"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:34" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#34"

/-- The heads `rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts.heads : List HeadSemantics := []

/-- RUBI 3.4 #35 -/
def rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting : CalculusRule where
  id := "integration.rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r"))))]
  independent := ["f", "g", "s", "r", "a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.int (.var "n"),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .int (.var "r"),
    .int (.var "s"),
    .or (.or (.eq (.var "q") (.int 1)) (.gt (.var "r") (.int 0))) (.gt (.int 0) (.var "s")),
    .or (.or (.eq (.var "q") (.int 1)) (.gt (.var "r") (.int 0))) (.gt (.int 0) (.var "r")),
    .or (.or (.eq (.var "q") (.int 1)) (.gt (.var "s") (.int 1))) (.gt (.int 0) (.var "s")),
    .or (.or (.eq (.var "q") (.int 1)) (.gt (.var "s") (.int 1))) (.gt (.int 0) (.var "r")),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "s") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203704
  description := "RUBI 3.4 #35"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:35" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#35"

/-- The heads `rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 3.4 #36 -/
def rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:36"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "s"))))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n"))))) (.var "p")))))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["f", "g", "s", "r", "a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .int (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "s")),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "s") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203705
  description := "RUBI 3.4 #36"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:36" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#36"

/-- The heads `rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

end

end OSR.Rubi
