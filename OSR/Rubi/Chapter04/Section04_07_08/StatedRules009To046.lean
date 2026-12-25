module

public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.8 u trig(a+b log(c x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.8 #7 -/
def rubi04_07_08Rule009PowerOfSinOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule009PowerOfSinOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205730
  description := "RUBI 4.7.8 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:7" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#7"

/-- The heads `rubi04_07_08Rule009PowerOfSinOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule009PowerOfSinOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #8 -/
def rubi04_07_08Rule010PowerOfCosOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule010PowerOfCosOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205731
  description := "RUBI 4.7.8 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:8" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#8"

/-- The heads `rubi04_07_08Rule010PowerOfCosOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule010PowerOfCosOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #17 -/
def rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205740
  description := "RUBI 4.7.8 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:17" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#17"

/-- The heads `rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #18 -/
def rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205741
  description := "RUBI 4.7.8 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:18" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#18"

/-- The heads `rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #21 -/
def rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansion : CalculusRule where
  id := "integration.rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d")) (.var "n")))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "n")))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d")) (.var "n"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "n"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))))]
  independent := ["h", "e", "f", "g", "m", "q", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205744
  description := "RUBI 4.7.8 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:21" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#21"

/-- The heads `rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #22 -/
def rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansion : CalculusRule where
  id := "integration.rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d")) (.var "n")))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "n")))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d")) (.var "n"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "n"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))))]
  independent := ["h", "e", "f", "g", "m", "q", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205745
  description := "RUBI 4.7.8 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:22" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#22"

/-- The heads `rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #23 -/
def rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansion : CalculusRule where
  id := "integration.rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))))]
  independent := ["i", "r", "h", "e", "f", "g", "m", "q", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "i") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205746
  description := "RUBI 4.7.8 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:23" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#23"

/-- The heads `rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #24 -/
def rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansion : CalculusRule where
  id := "integration.rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "i") (.var "x")) (.var "r"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "n"))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "n")))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app1 .ln (.app2 .mul (.var "g") (.pow (.var "x") (.var "m"))))))) (.var "q"))))]
  independent := ["i", "r", "h", "e", "f", "g", "m", "q", "d", "a", "b", "c", "n"]
  conditions := [.ne (.var "i") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205747
  description := "RUBI 4.7.8 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:24" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#24"

/-- The heads `rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #25 -/
def rubi04_07_08Rule029PowerOfTanOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule029PowerOfTanOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:25"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .tan (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .mul (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.int (-1)))) (.var "p")))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205748
  description := "RUBI 4.7.8 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:25" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#25"

/-- The heads `rubi04_07_08Rule029PowerOfTanOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule029PowerOfTanOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #26 -/
def rubi04_07_08Rule030PowerOfCotOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule030PowerOfCotOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:26"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cot (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.int (-1)))) (.var "p")))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205749
  description := "RUBI 4.7.8 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:26" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#26"

/-- The heads `rubi04_07_08Rule030PowerOfCotOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule030PowerOfCotOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #29 -/
def rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .tan (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .mul (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.int (-1)))) (.var "p"))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205752
  description := "RUBI 4.7.8 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:29" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#29"

/-- The heads `rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #30 -/
def rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cot (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.int (-1)))) (.var "p"))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205753
  description := "RUBI 4.7.8 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:30" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#30"

/-- The heads `rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #33 -/
def rubi04_07_08Rule037PowerOfSecOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule037PowerOfSecOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:33"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "d")) (.var "p")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205756
  description := "RUBI 4.7.8 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:33" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#33"

/-- The heads `rubi04_07_08Rule037PowerOfSecOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule037PowerOfSecOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #34 -/
def rubi04_07_08Rule038PowerOfCscOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule038PowerOfCscOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:34"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "p")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "d")) (.var "p")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205757
  description := "RUBI 4.7.8 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:34" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#34"

/-- The heads `rubi04_07_08Rule038PowerOfCscOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule038PowerOfCscOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #35 -/
def rubi04_07_08Rule039PowerOfSecOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule039PowerOfSecOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:35"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205758
  description := "RUBI 4.7.8 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:35" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#35"

/-- The heads `rubi04_07_08Rule039PowerOfSecOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule039PowerOfSecOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #36 -/
def rubi04_07_08Rule040PowerOfCscOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule040PowerOfCscOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:36"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205759
  description := "RUBI 4.7.8 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:36" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#36"

/-- The heads `rubi04_07_08Rule040PowerOfCscOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule040PowerOfCscOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #39 -/
def rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "d")) (.var "p")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205762
  description := "RUBI 4.7.8 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:39" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#39"

/-- The heads `rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #40 -/
def rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "p")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "d")) (.var "p")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205763
  description := "RUBI 4.7.8 #40"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:40" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#40"

/-- The heads `rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #41 -/
def rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205764
  description := "RUBI 4.7.8 #41"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:41" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#41"

/-- The heads `rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #42 -/
def rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewriting : CalculusRule where
  id := "integration.rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.nint (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205765
  description := "RUBI 4.7.8 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:42" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#42"

/-- The heads `rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

end

end OSR.Rubi
