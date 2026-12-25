module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section

/-! # Rubi section 4.3.1.2: substitution rules for ℂ off the branch cuts of the new bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 4.3.1.2 #28, off a branch cut -/
def rubi04_03_01_02Rule028SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_03_01_02Rule028SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .root (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.var "x")) (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.var "b") (.int 2)) (.int (-1))))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["e", "f", "m", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))]
  priority := 204719
  description := "Rubi 4.17.3.0 4.3.1.2 #28, off a branch cut"
  provenance := releaseProvenance "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#28"

/-- The heads `rubi04_03_01_02Rule028SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_03_01_02Rule028SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.3.1.2 #30, off a branch cut -/
def rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m:30"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])))) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.pow (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.var "x")) (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.var "b") (.int 2)) (.int (-1))))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["d", "e", "f", "m", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .int (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))]
  priority := 204721
  description := "Rubi 4.17.3.0 4.3.1.2 #30, off a branch cut"
  provenance := releaseProvenance "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#30"

/-- The heads `rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
