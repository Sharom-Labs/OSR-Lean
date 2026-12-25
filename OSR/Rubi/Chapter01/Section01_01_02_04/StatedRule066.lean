module

public import OSR.Heads.AppellF1
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.4 #84 -/
def rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm : CalculusRule where
  id := "integration.rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:84"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.pow (.var "c") (.var "q"))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.int (-1)) (.var "q")), (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))) (.pow (.var "c") (.int (-1))))])))
  independent := ["e", "m", "a", "b", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 1),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "q")) (.gt (.var "c") (.int 0)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 200578
  description := "RUBI 1.1.2.4 #84"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:84" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m#84"

/-- The heads `rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.appellF1]

/-- RUBI 1.1.2.4 #84 for `p` and `q` that are not negative integers, off the poles. -/
def rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:84"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.pow (.var "c") (.var "q"))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.int (-1)) (.var "q")), (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))) (.pow (.var "c") (.int (-1))))])))
  independent := ["e", "m", "a", "b", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 1),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "q")) (.gt (.var "c") (.int 0)),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .or (.nint (.var "q")) (.ge (.var "q") (.int 0)),
    .or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))]
  priority := 200578
  description := "RUBI 1.1.2.4 #84"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:84" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m#84"

/-- The heads `rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm.heads

end

end OSR.Rubi
