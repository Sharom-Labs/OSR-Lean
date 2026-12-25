module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.1.3.2: x over a root, variants

Rules with `y = x^(n/k)/D^(1/k)` in a form that RUBI doesn't print.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.2 #56, off the branch cut -/
def rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:56"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n", "p"]
  conditions := [.int (.var "n"), .nint (.var "p"), .int (.var "m"), .ne (.var "n") (.int 0), .ne (.var "a") (.int 0)]
  priority := 201096
  description := "RUBI 1.1.3.2 #56, off the branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:56" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#56"
  offCutComplex := [(.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))]

/-- The heads of `rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts`. -/
noncomputable def rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 1.1.3.2 #56, for both signs of a -/
def rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm : CalculusRule where
  id := "integration.rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:56"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n", "p"]
  conditions := [.int (.var "n"), .nint (.var "p"), .int (.var "m"), .ne (.var "n") (.int 0), .ne (.var "a") (.int 0)]
  priority := 201096
  description := "RUBI 1.1.3.2 #56, for both signs of a"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:56" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#56"

/-- The heads of `rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm`. -/
noncomputable def rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionAbsoluteValueForm.heads : List HeadSemantics := []

/-- RUBI 1.1.3.2 #55, corrected -/
def rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected : CalculusRule where
  id := "integration.rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:55"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.pow (.app2 .mul (.var "a1") (.var "a2")) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))) (.int (-1)))))]
  independent := ["m", "a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0), .int (.app2 .mul (.int 2) (.var "n")), .nint (.var "p"), .int (.var "m"), .int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))), .ne (.var "n") (.int 0), .ne (.var "a1") (.int 0), .ne (.var "a2") (.int 0)]
  priority := 201095
  description := "RUBI 1.1.3.2 #55, corrected"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:55" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#55"

/-- The heads of `rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected`. -/
noncomputable def rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads : List HeadSemantics := []

/-- RUBI 1.1.3.2 #57, corrected -/
def rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected : CalculusRule where
  id := "integration.rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:57"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a1") (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))))) (.pow (.app2 .mul (.var "a2") (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))) (.int (-1)))))]
  independent := ["m", "a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0), .int (.app2 .mul (.int 2) (.var "n")), .nint (.var "p"), .int (.var "m"), .or (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))) (.gt (.var "a1") (.int 0)), .or (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))) (.gt (.var "a2") (.int 0)), .ne (.var "n") (.int 0), .ne (.var "a1") (.int 0), .ne (.var "a2") (.int 0)]
  priority := 201097
  description := "RUBI 1.1.3.2 #57, corrected"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:57" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#57"

/-- The heads of `rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected`. -/
noncomputable def rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads : List HeadSemantics := []

/-- RUBI 1.1.3.2 #57, corrected, off the branch cuts -/
def rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAwayFromBranchCuts"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:57"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a1") (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))))) (.pow (.app2 .mul (.var "a2") (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))) (.int (-1)))))]
  independent := ["m", "a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0), .int (.app2 .mul (.int 2) (.var "n")), .nint (.var "p"), .int (.var "m"), .ne (.var "n") (.int 0), .ne (.var "a1") (.int 0), .ne (.var "a2") (.int 0)]
  priority := 201097
  description := "RUBI 1.1.3.2 #57, corrected, off the branch cuts"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:57" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#57"
  offCutComplex := [(.app2 .mul (.var "a1") (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.int (-1)))), (.app2 .mul (.var "a2") (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.int (-1))))]

/-- The heads of `rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAwayFromBranchCuts`. -/
noncomputable def rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 1.1.3.2 #57, corrected, for both signs of a1 and a2 -/
def rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAbsoluteValueForm : CalculusRule where
  id := "integration.rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAbsoluteValueForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:57"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .mul (.var "a1") (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))))) (.pow (.app1 .abs (.app2 .mul (.var "a2") (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))) (.int (-1)))))]
  independent := ["m", "a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0), .int (.app2 .mul (.int 2) (.var "n")), .nint (.var "p"), .int (.var "m"), .ne (.var "n") (.int 0), .ne (.var "a1") (.int 0), .ne (.var "a2") (.int 0)]
  priority := 201097
  description := "RUBI 1.1.3.2 #57, corrected, for both signs of a1 and a2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:57" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#57"

/-- The heads of `rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAbsoluteValueForm`. -/
noncomputable def rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedAbsoluteValueForm.heads : List HeadSemantics := []

end OSR.Rubi
