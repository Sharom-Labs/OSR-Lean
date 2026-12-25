module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.4.2 Algebraic function normalization: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #28 -/
def rubi01_04_02Rule005BinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule005BinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:28"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))]
  independent := ["u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203206
  description := "RUBI 1.3.4 #28"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:28" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#28"

/-- The heads `rubi01_04_02Rule005BinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule005BinomialPowerUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #29 -/
def rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))))]
  independent := ["c", "m", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203207
  description := "RUBI 1.3.4 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:29" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#29"

/-- The heads `rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule006XPowerTimesBinomialPowerUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #30 -/
def rubi01_04_02Rule007TwoBinomialPowersUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule007TwoBinomialPowersUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q"))))]
  independent := ["u0", "u1", "un", "p", "v0", "v1", "vn", "q"]
  conditions := [.eq (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "vn"))) (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203208
  description := "RUBI 1.3.4 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:30" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#30"

/-- The heads `rubi01_04_02Rule007TwoBinomialPowersUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule007TwoBinomialPowersUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #31 -/
def rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q"))))]
  independent := ["e", "m", "u0", "u1", "un", "p", "v0", "v1", "vn", "q"]
  conditions := [.eq (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "vn"))) (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203209
  description := "RUBI 1.3.4 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:31" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#31"

/-- The heads `rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule008XPowerTimesTwoBinomialPowersUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #32 -/
def rubi01_04_02Rule009ThreeBinomialPowersUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule009ThreeBinomialPowersUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "m")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p"))) (.pow (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.pow (.var "x") (.var "wn")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "m")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p"))) (.pow (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.pow (.var "x") (.var "wn")))) (.var "q"))))]
  independent := ["u0", "u1", "un", "m", "v0", "v1", "vn", "p", "w0", "w1", "wn", "q"]
  conditions := [.eq (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "vn"))) (.int 0),
    .eq (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "wn"))) (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "w1") (.int 0),
    .ne (.var "wn") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203210
  description := "RUBI 1.3.4 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:32" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#32"

/-- The heads `rubi01_04_02Rule009ThreeBinomialPowersUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule009ThreeBinomialPowersUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #33 -/
def rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q"))) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "r")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q"))) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "r"))))]
  independent := ["g", "m", "u0", "u1", "un", "p", "v0", "v1", "vn", "q", "z0", "z1", "zn", "r"]
  conditions := [.eq (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "vn"))) (.int 0),
    .eq (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "zn"))) (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "z1") (.int 0),
    .ne (.var "zn") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 203211
  description := "RUBI 1.3.4 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:33" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#33"

/-- The heads `rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule010XPowerTimesThreeBinomialPowersUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #44 -/
def rubi01_04_02Rule018TrinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule018TrinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:44"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))]
  independent := ["u0", "u1", "un", "u2", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203219
  description := "RUBI 1.3.4 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:44" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#44"

/-- The heads `rubi01_04_02Rule018TrinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule018TrinomialPowerUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #45 -/
def rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p"))))]
  independent := ["d", "m", "u0", "u1", "un", "u2", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203220
  description := "RUBI 1.3.4 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:45" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#45"

/-- The heads `rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule019XPowerTimesTrinomialPowerUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #46 -/
def rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.var "v2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "vn"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.var "v2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "vn"))))) (.var "p"))))]
  independent := ["u0", "u1", "un", "q", "v0", "v1", "vn", "v2", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "v2") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203221
  description := "RUBI 1.3.4 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:46" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#46"

/-- The heads `rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule020BinomialPowerTimesTrinomialPowerUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #47 -/
def rubi01_04_02Rule021TwoBinomialPowersUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule021TwoBinomialPowersUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "q")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "q")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p"))))]
  independent := ["u0", "u1", "un", "q", "v0", "v1", "vn", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203222
  description := "RUBI 1.3.4 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:47" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#47"

/-- The heads `rubi01_04_02Rule021TwoBinomialPowersUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule021TwoBinomialPowersUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #48 -/
def rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p"))))]
  independent := ["f", "m", "z0", "z1", "zn", "q", "u0", "u1", "un", "u2", "p"]
  conditions := [.ne (.var "z1") (.int 0),
    .ne (.var "zn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203223
  description := "RUBI 1.3.4 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:48" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#48"

/-- The heads `rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule022XPowerTimesBinomialPowerTimesTrinomialPowerUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #49 -/
def rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))))]
  independent := ["f", "m", "z0", "z1", "zn", "q", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "z1") (.int 0),
    .ne (.var "zn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203224
  description := "RUBI 1.3.4 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:49" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#49"

/-- The heads `rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule023XPowerTimesTwoBinomialPowersUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.4.2 #24 -/
def rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p"))))]
  independent := ["z0", "z1", "zn", "q", "u0", "u1", "un", "u2", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "z1") (.int 0),
    .ne (.var "zn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203225
  description := "RUBI 1.4.2 #24"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization:24" "1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization.m#24"

/-- The heads `rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule024PolynomialTimesBinomialPowerTimesTrinomialPowerUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.4.2 #25 -/
def rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))))]
  independent := ["z0", "z1", "zn", "q", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "z1") (.int 0),
    .ne (.var "zn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203226
  description := "RUBI 1.4.2 #25"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization:25" "1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization.m#25"

/-- The heads `rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule025PolynomialTimesTwoBinomialPowersUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #52 -/
def rubi01_04_02Rule026PowerOfXPowerSumUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule026PowerOfXPowerSumUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:52"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p")))]
  independent := ["u0", "uq", "u1", "un", "u2", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "uq") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203227
  description := "RUBI 1.3.4 #52"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:52" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#52"

/-- The heads `rubi01_04_02Rule026PowerOfXPowerSumUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule026PowerOfXPowerSumUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #53 -/
def rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p"))))]
  independent := ["d", "m", "u0", "uq", "u1", "un", "u2", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "uq") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203228
  description := "RUBI 1.3.4 #53"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:53" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#53"

/-- The heads `rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule027XPowerTimesPowerOfXPowerSumUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #54 -/
def rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p"))))]
  independent := ["z0", "z1", "zn", "u0", "uq", "u1", "un", "u2", "p"]
  conditions := [.eq (.app2 .add (.var "zn") (.app2 .mul (.int (-1)) (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "uq"))))) (.int 0),
    .ne (.var "z1") (.int 0),
    .ne (.var "zn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "uq") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203229
  description := "RUBI 1.3.4 #54"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:54" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#54"

/-- The heads `rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule028BinomialTimesPowerOfXPowerSumUnevaluated.heads : List HeadSemantics := []

/-- RUBI 1.3.4 #55 -/
def rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluated : CalculusRule where
  id := "integration.rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluated"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p"))))]
  independent := ["f", "m", "z0", "z1", "zn", "u0", "uq", "u1", "un", "u2", "p"]
  conditions := [.eq (.app2 .add (.var "zn") (.app2 .mul (.int (-1)) (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "uq"))))) (.int 0),
    .ne (.var "z1") (.int 0),
    .ne (.var "zn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "uq") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203230
  description := "RUBI 1.3.4 #55"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:55" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#55"

/-- The heads `rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi01_04_02Rule029XPowerTimesBinomialTimesPowerOfXPowerSumUnevaluated.heads : List HeadSemantics := []

end

end OSR.Rubi
