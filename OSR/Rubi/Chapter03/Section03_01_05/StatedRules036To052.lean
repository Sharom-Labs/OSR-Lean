module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.1.5 u (a+b log(c x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.1.5 #26 -/
def rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution : CalculusRule where
  id := "integration.rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:26"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .ln (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "v1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .ln (.var "x")))) (.var "q"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["a", "b", "v0", "v1", "p", "c", "d", "q"]
  conditions := [.ne (.var "v0") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203517
  description := "RUBI 3.1.5 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:26" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#26"

/-- The heads `rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule036TwoPowersOfLinearInLogOfLinearSubstitution.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #52 -/
def rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution : CalculusRule where
  id := "integration.rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:52"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .ln (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "v1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "u1") (.var "x")) (.pow (.var "v1") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .ln (.var "x")))) (.var "q"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["u0", "u1", "m", "a", "b", "v0", "v1", "p", "c", "d", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "u1") (.var "v0")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "u0")) (.var "v1"))) (.int 0),
    .ne (.var "v0") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203522
  description := "RUBI 3.1.5 #52"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:52" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#52"

/-- The heads `rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule041LinearPowerTimesTwoPowersOfLinearInLogOfLinearSubstitution.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #31 -/
def rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated : CalculusRule where
  id := "integration.rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["d", "u0", "u1", "un", "r", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203526
  description := "RUBI 3.1.5 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:31" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#31"

/-- The heads `rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule045LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #35 -/
def rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated : CalculusRule where
  id := "integration.rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "r"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "r"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["g", "q", "d", "u0", "u1", "un", "r", "a", "b", "c", "n", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203533
  description := "RUBI 3.1.5 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:35" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#35"

/-- The heads `rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi03_01_05Rule052XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
