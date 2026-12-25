module

public import OSR.Heads.AppellF1
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.3 #73 -/
def rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:73"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "n")) (.pow (.var "e") (.var "p"))) (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "x")) (.pow (.var "e") (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.var "c") (.int 0),
    .or (.int (.var "p")) (.gt (.var "e") (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200176
  description := "Rubi 4.17.3.0 1.1.1.3 #73"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#73"

/-- The heads `rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.appellF1]

/-- RUBI 1.1.1.3 release #73 for `p` that is not a negative integer. -/
def rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:73"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "n")) (.pow (.var "e") (.var "p"))) (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "x")) (.pow (.var "e") (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.var "c") (.int 0),
    .or (.int (.var "p")) (.gt (.var "e") (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0))]
  priority := 200176
  description := "Rubi 4.17.3.0 1.1.1.3 #73"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#73"

/-- The heads `rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm.heads

/-- Rubi 4.17.3.0 1.1.1.3 #74 -/
def rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:74"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "n") (.int 2)), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200177
  description := "Rubi 4.17.3.0 1.1.1.3 #74"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#74"

/-- The heads `rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.appellF1]

/-- RUBI 1.1.1.3 release #74 for `p` that is not a negative integer and `d e - c f ≠ 0`. -/
def rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:74"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "n") (.int 2)), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)]
  priority := 200177
  description := "Rubi 4.17.3.0 1.1.1.3 #74"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#74"

/-- The heads `rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm.heads

/-- Rubi 4.17.3.0 1.1.1.3 #76 -/
def rubi01_01_01_03Rule076ThreeLinearPowersClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Rule076ThreeLinearPowersClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:76"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))])))
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.nint (.var "n")) (.ge (.var "n") (.int 0)),
    .int (.var "p"),
    .ge (.var "p") (.int 0),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
  priority := 200179
  description := "Rubi 4.17.3.0 1.1.1.3 #76"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#76"

/-- The heads `rubi01_01_01_03Rule076ThreeLinearPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule076ThreeLinearPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.appellF1]

/-- Rubi 4.17.3.0 1.1.1.3 #78 -/
def rubi01_01_01_03Rule078ThreeLinearPowersClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Rule078ThreeLinearPowersClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:78"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))])))
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.nint (.var "n")) (.ge (.var "n") (.int 0)),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0)),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
  priority := 200181
  description := "Rubi 4.17.3.0 1.1.1.3 #78"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#78"

/-- The heads `rubi01_01_01_03Rule078ThreeLinearPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule078ThreeLinearPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.appellF1]

/-- RUBI 1.1.1.3 #61 -/
def rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:61"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "n")) (.pow (.var "e") (.var "p"))) (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "x")) (.pow (.var "e") (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.var "c") (.int 0),
    .or (.int (.var "p")) (.gt (.var "e") (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200245
  description := "RUBI 1.1.1.3 #61"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:61" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#61"

/-- The heads `rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.appellF1]

/-- RUBI 1.1.1.3 #61 for `p` that is not a negative integer. -/
def rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:61"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "n")) (.pow (.var "e") (.var "p"))) (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "x")) (.pow (.var "e") (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.var "c") (.int 0),
    .or (.int (.var "p")) (.gt (.var "e") (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0))]
  priority := 200245
  description := "RUBI 1.1.1.3 #61"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:61" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#61"

/-- The heads `rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm.heads

/-- RUBI 1.1.1.3 #62 -/
def rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:62"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "n") (.int 2)), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200246
  description := "RUBI 1.1.1.3 #62"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:62" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#62"

/-- The heads `rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.appellF1]

/-- RUBI 1.1.1.3 #62 for `p` that is not a negative integer and `d e - c f ≠ 0`. -/
def rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:62"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "n") (.int 2)), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))])))
  independent := ["b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)]
  priority := 200246
  description := "RUBI 1.1.1.3 #62"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:62" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#62"

/-- The heads `rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormNondegenerate.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm.heads

/-- RUBI 1.1.1.3 #64 -/
def rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:64"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))])))
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.nint (.var "n")) (.ge (.var "n") (.int 0)),
    .int (.var "p"),
    .ge (.var "p") (.int 0),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
  priority := 200248
  description := "RUBI 1.1.1.3 #64"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:64" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#64"

/-- The heads `rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.appellF1]

/-- RUBI 1.1.1.3 #66 -/
def rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:66"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))])))
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0)),
    .or (.nint (.var "n")) (.ge (.var "n") (.int 0)),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.int 0)),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .or (.nint (.app2 .add (.var "m") (.int 1))) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)]
  priority := 200250
  description := "RUBI 1.1.1.3 #66"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:66" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#66"

/-- The heads `rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule066ThreeLinearPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.appellF1]

end

end OSR.Rubi
