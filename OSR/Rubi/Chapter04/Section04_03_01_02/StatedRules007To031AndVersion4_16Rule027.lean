module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.3.1.2 (d sec)^m (a+b tan)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.3.1.2 #7 -/
def rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewriting : CalculusRule where
  id := "integration.rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewriting"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int 2) (.fn "k" (.args [(.var "n")])))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")) (.int (-1)))))]
  independent := ["d", "e", "f", "m", "a", "b", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.var "n")) (.int 0),
    .int (.fn "k" (.args [(.var "n")])),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204700
  description := "RUBI 4.3.1.2 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:7" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#7"

/-- The heads `rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.3.1.2 #30 -/
def rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m:30"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])))) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.pow (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.var "x")) (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.var "b") (.int 2)) (.int (-1))))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["d", "e", "f", "m", "a", "b", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .nint (.var "m"),
    .int (.var "n"),
    .int (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204721
  description := "Rubi 4.17.3.0 4.3.1.2 #30"
  provenance := releaseProvenance "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#30"

/-- The heads `rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.3.1.2 #31 -/
def rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])))) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.app2 .add (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "b") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))]))) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.int 2)))) (.int (-1))))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .root (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.int 2))) (.int (-1))))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.int 2)))) (.int (-1))))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .root (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.int 2))) (.int (-1))))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))]
  independent := ["d", "e", "f", "m", "a", "b", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .nint (.var "m"),
    .nint (.var "n"),
    .int (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 204722
  description := "Rubi 4.17.3.0 4.3.1.2 #31"
  provenance := releaseProvenance "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#31"

/-- The heads `rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.3.1.2 #27 -/
def rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitution : CalculusRule where
  id := "integration.rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])))) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.pow (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.var "x")) (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.var "b") (.int 2)) (.int (-1))))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["d", "e", "f", "m", "a", "b", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .nint (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.fn "k" (.args [(.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))])),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204730
  description := "RUBI 4.3.1.2 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:27" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#27"

/-- The heads `rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
