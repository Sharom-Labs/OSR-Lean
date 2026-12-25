module

public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.7.8: powers of a sine or cosine of a + b ln x off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.7.8 #7, off the branch cuts -/
def rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 205730
  description := "RUBI 4.7.8 #7, off the branch cuts"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:7" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#7"

/-- The heads `rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #8, off the branch cuts -/
def rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 205731
  description := "RUBI 4.7.8 #8, off the branch cuts"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:8" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#8"

/-- The heads `rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #17, off the branch cuts -/
def rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 205740
  description := "RUBI 4.7.8 #17, off the branch cuts"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:17" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#17"

/-- The heads `rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #18, off the branch cuts -/
def rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 205741
  description := "RUBI 4.7.8 #18, off the branch cuts"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:18" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#18"

/-- The heads `rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #35, off the branch cuts -/
def rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:35"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 205758
  description := "RUBI 4.7.8 #35, off the branch cuts"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:35" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#35"

/-- The heads `rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #36, off the branch cuts -/
def rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:36"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 205759
  description := "RUBI 4.7.8 #36, off the branch cuts"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:36" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#36"

/-- The heads `rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #41, off the branch cuts -/
def rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .sec (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d"))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 205764
  description := "RUBI 4.7.8 #41, off the branch cuts"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:41" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#41"

/-- The heads `rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.7.8 #42, off the branch cuts -/
def rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .csc (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "d")) (.var "p")))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "d"))))), (.var "x")]
  priority := 205765
  description := "RUBI 4.7.8 #42, off the branch cuts"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:42" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#42"

/-- The heads `rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

end OSR.Rubi
