module

public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.7.8: trigonometric functions of a + b ln x in terms of powers of x, off the cut of ln x -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.7.8 #25, off the branch cut -/
def rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:25"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .tan (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .mul (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.int (-1)))) (.var "p")))]
  independent := ["d", "a", "b", "p"]
  conditions := []
  offCutComplex := [(.var "x")]
  priority := 205748
  description := "RUBI 4.7.8 #25, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:25" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#25"

/-- The heads `rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #26, off the branch cut -/
def rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:26"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cot (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.int (-1)))) (.var "p")))]
  independent := ["d", "a", "b", "p"]
  conditions := []
  offCutComplex := [(.var "x")]
  priority := 205749
  description := "RUBI 4.7.8 #26, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:26" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#26"

/-- The heads `rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #29, off the branch cut -/
def rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .tan (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .mul (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.int (-1)))) (.var "p"))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := []
  offCutComplex := [(.var "x")]
  priority := 205752
  description := "RUBI 4.7.8 #29, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:29" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#29"

/-- The heads `rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #30, off the branch cut -/
def rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cot (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.int (-1)))) (.var "p"))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := []
  offCutComplex := [(.var "x")]
  priority := 205753
  description := "RUBI 4.7.8 #30, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:30" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#30"

/-- The heads `rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #33, off the branch cut -/
def rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:33"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "d")) (.var "p")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.int (.var "p")]
  offCutComplex := [(.var "x")]
  priority := 205756
  description := "RUBI 4.7.8 #33, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:33" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#33"

/-- The heads `rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #34, off the branch cut -/
def rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:34"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "p")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "d")) (.var "p")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.int (.var "p")]
  offCutComplex := [(.var "x")]
  priority := 205757
  description := "RUBI 4.7.8 #34, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:34" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#34"

/-- The heads `rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #39, off the branch cut -/
def rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "d")) (.var "p")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.int (.var "p")]
  offCutComplex := [(.var "x")]
  priority := 205762
  description := "RUBI 4.7.8 #39, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:39" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#39"

/-- The heads `rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #40, off the branch cut -/
def rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-2)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "p")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "d")) (.var "p")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.int (.var "p")]
  offCutComplex := [(.var "x")]
  priority := 205763
  description := "RUBI 4.7.8 #40, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:40" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#40"

/-- The heads `rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #5, off the branch cut -/
def rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.pow (.var "b") (.var "p"))) (.pow (.var "d") (.var "p"))) (.pow (.var "p") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "d") (.int 2))) (.var "p"))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.pow (.var "p") (.int (-1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")))) (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.var "p") (.int (-1))))))) (.var "p")))]
  independent := ["d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 205728
  description := "RUBI 4.7.8 #5, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:5" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#5"

/-- The heads `rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.8 #6, off the branch cut -/
def rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.int 2) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "d") (.int 2))) (.var "p"))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.pow (.var "p") (.int (-1)))))) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.var "d") (.int 2))) (.var "p"))) (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.var "p") (.int (-1))))))) (.var "p")))]
  independent := ["d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 205729
  description := "RUBI 4.7.8 #6, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:6" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#6"

/-- The heads `rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.8 #15, off the branch cut -/
def rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "m") (.int 1)) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.pow (.var "b") (.var "p"))) (.pow (.var "d") (.var "p"))) (.pow (.var "p") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.var "p") (.int (-1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))))) (.pow (.var "x") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "p") (.int (-1))))))) (.var "p"))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 205738
  description := "RUBI 4.7.8 #15, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:15" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#15"

/-- The heads `rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.8 #16, off the branch cut -/
def rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.int 2) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.var "p") (.int (-1)))))) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.pow (.var "d") (.int 2))) (.var "p")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))) (.pow (.var "x") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "p") (.int (-1))))))) (.var "p"))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 205739
  description := "RUBI 4.7.8 #16, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:16" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#16"

/-- The heads `rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
