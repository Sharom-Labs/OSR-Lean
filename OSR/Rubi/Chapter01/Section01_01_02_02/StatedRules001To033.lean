module

public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.2.2 (c x)^m (a+b x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.2 #4 -/
def rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))
  independent := ["a", "b"]
  conditions := [.ne (.fn "k" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200421
  description := "RUBI 1.1.2.2 #4"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:4" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p.m#4"

/-- The heads `rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm.heads : List HeadSemantics := []

/-- RUBI 1.1.2.2 #16 -/
def rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated : CalculusRule where
  id := "integration.rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 3),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200435
  description := "RUBI 1.1.2.2 #16"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:16" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p.m#16"

/-- The heads `rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.1.2.2 #34 -/
def rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:34"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "k" (.args [(.var "p")])) (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))))) (.pow (.int 2) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.fn "k" (.args [(.var "p")])) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.fn "k" (.args [(.var "p")]))))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.int (-1)))))]
  independent := ["m", "a", "b", "p"]
  conditions := [.or (.nrat (.var "p")) (.eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))),
    .rat (.var "p"),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.var "a") (.int 0)]
  priority := 200453
  description := "RUBI 1.1.2.2 #34"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:34" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p.m#34"

/-- The heads `rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

end

end OSR.Rubi
