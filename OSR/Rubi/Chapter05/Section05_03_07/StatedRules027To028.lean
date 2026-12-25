module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.3.7 Miscellaneous inverse tangent: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.3.7 #74 -/
def rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution : CalculusRule where
  id := "integration.rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:74"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2"))))) (.pow (.app2 .mul (.int 4) (.var "v2")) (.int (-1)))) (.var "n")) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.app1 .sec (.var "x")) (.app2 .mul (.int 2) (.app2 .add (.var "n") (.int 1))))))]
  substs := [("I1", (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  independent := ["a", "b", "v0", "v1", "v2", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "v2") (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.pow (.var "a") (.int 2))) (.pow (.var "v1") (.int 2))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.int 2)) (.var "a")) (.var "b")) (.app2 .mul (.app2 .mul (.int 4) (.var "v1")) (.var "v2"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.pow (.var "b") (.int 2))) (.app2 .mul (.int 4) (.pow (.var "v2") (.int 2)))) (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)))]
  priority := 206469
  description := "RUBI 5.3.7 #74"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:74" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#74"

/-- The heads `rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule027FunctionOfArctanOfLinearTimesQuadraticPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 5.3.7 #75 -/
def rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution : CalculusRule where
  id := "integration.rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:75"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))])) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2"))))) (.pow (.app2 .mul (.int 4) (.var "v2")) (.int (-1)))) (.var "n"))) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.app1 .csc (.var "x")) (.app2 .mul (.int 2) (.app2 .add (.var "n") (.int 1))))))]
  substs := [("I1", (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "v0", "v1", "v2", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "v2") (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.pow (.var "a") (.int 2))) (.pow (.var "v1") (.int 2))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.int 2)) (.var "a")) (.var "b")) (.app2 .mul (.app2 .mul (.int 4) (.var "v1")) (.var "v2"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.pow (.var "b") (.int 2))) (.app2 .mul (.int 4) (.pow (.var "v2") (.int 2)))) (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))) (.int 2)))]
  priority := 206470
  description := "RUBI 5.3.7 #75"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:75" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#75"

/-- The heads `rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi05_03_07Rule028FunctionOfArccotOfLinearTimesQuadraticPowerSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
