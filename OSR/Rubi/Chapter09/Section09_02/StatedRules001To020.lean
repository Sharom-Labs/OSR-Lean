module

public import OSR.Heads.Comparison
public import OSR.Heads.Derivative
public import OSR.Heads.Hypergeometric2F1
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.2 Piecewise linear functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.2 #1 -/
def rubi09_02Rule001FunctionPowerSubstitution : CalculusRule where
  id := "integration.rubi09_02Rule001FunctionPowerSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.fn "u" (.args [(.var "x")])) (.var "m"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.var "m")))]
  substs := [("I1", (.fn "u" (.args [(.var "x")])))]
  independent := ["m"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])]
  priority := 208120
  description := "RUBI 9.2 #1"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:1" "9 Miscellaneous/9.2 Piecewise linear functions.m#1"

/-- The heads `rubi09_02Rule001FunctionPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule001FunctionPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #2 -/
def rubi09_02Rule002FunctionOverFunctionReduction : CalculusRule where
  id := "integration.rubi09_02Rule002FunctionOverFunctionReduction"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.var "x")) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [])]
  priority := 208121
  description := "RUBI 9.2 #2"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:2" "9 Miscellaneous/9.2 Piecewise linear functions.m#2"

/-- The heads `rubi09_02Rule002FunctionOverFunctionReduction` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule002FunctionOverFunctionReduction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #3 -/
def rubi09_02Rule003FunctionPowerOverFunctionReduction : CalculusRule where
  id := "integration.rubi09_02Rule003FunctionPowerOverFunctionReduction"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "n")) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "n")) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.var "n")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .ne (.var "n") (.int 0)]
  priority := 208122
  description := "RUBI 9.2 #3"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:3" "9 Miscellaneous/9.2 Piecewise linear functions.m#3"

/-- The heads `rubi09_02Rule003FunctionPowerOverFunctionReduction` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule003FunctionPowerOverFunctionReduction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #4 -/
def rubi09_02Rule004OneOverTwoFunctionsExpansion : CalculusRule where
  id := "integration.rubi09_02Rule004OneOverTwoFunctionsExpansion"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args [])]
  priority := 208123
  description := "RUBI 9.2 #4"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:4" "9 Miscellaneous/9.2 Piecewise linear functions.m#4"

/-- The heads `rubi09_02Rule004OneOverTwoFunctionsExpansion` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule004OneOverTwoFunctionsExpansion.heads : List HeadSemantics := [OSR.Heads.derivative, Heads.nowhereEqual, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #7 -/
def rubi09_02Rule007FunctionPowerOverFunctionReduction : CalculusRule where
  id := "integration.rubi09_02Rule007FunctionPowerOverFunctionReduction"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "n")) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .ne (.var "n") (.int (-1)),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args [])]
  priority := 208126
  description := "RUBI 9.2 #7"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:7" "9 Miscellaneous/9.2 Piecewise linear functions.m#7"

/-- The heads `rubi09_02Rule007FunctionPowerOverFunctionReduction` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule007FunctionPowerOverFunctionReduction.heads : List HeadSemantics := [OSR.Heads.derivative, Heads.nowhereEqual, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #8 -/
def rubi09_02Rule008FunctionPowerOverFunctionClosedForm : CalculusRule where
  id := "integration.rubi09_02Rule008FunctionPowerOverFunctionClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "n")) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.int 1), (.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "n") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.int (-1))))])))
  independent := ["n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .or (.nint (.var "n")) (.gt (.app2 .add (.var "n") (.int 1)) (.int 0)),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args [])]
  offCutComplex := [(.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.int (-1))))]
  priority := 208127
  description := "RUBI 9.2 #8"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:8" "9 Miscellaneous/9.2 Piecewise linear functions.m#8"

/-- The heads `rubi09_02Rule008FunctionPowerOverFunctionClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule008FunctionPowerOverFunctionClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1, OSR.Heads.derivative, Heads.nowhereEqual, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #11 -/
def rubi09_02Rule011TwoFunctionPowersClosedForm : CalculusRule where
  id := "integration.rubi09_02Rule011TwoFunctionPowersClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1))))
  independent := ["m", "n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args [])]
  priority := 208130
  description := "RUBI 9.2 #11"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:11" "9 Miscellaneous/9.2 Piecewise linear functions.m#11"

/-- The heads `rubi09_02Rule011TwoFunctionPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule011TwoFunctionPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative, Heads.nowhereEqual, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #14 -/
def rubi09_02Rule014TwoFunctionPowersReduction : CalculusRule where
  id := "integration.rubi09_02Rule014TwoFunctionPowersReduction"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["m", "n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)]
  priority := 208133
  description := "RUBI 9.2 #14"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:14" "9 Miscellaneous/9.2 Piecewise linear functions.m#14"

/-- The heads `rubi09_02Rule014TwoFunctionPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule014TwoFunctionPowersReduction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #15 -/
def rubi09_02Rule015TwoFunctionPowersReduction : CalculusRule where
  id := "integration.rubi09_02Rule015TwoFunctionPowersReduction"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))))]
  independent := ["m", "n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int (-1)),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args [])]
  priority := 208134
  description := "RUBI 9.2 #15"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:15" "9 Miscellaneous/9.2 Piecewise linear functions.m#15"

/-- The heads `rubi09_02Rule015TwoFunctionPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule015TwoFunctionPowersReduction.heads : List HeadSemantics := [OSR.Heads.derivative, Heads.nowhereEqual, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #16 -/
def rubi09_02Rule016TwoFunctionPowersReduction : CalculusRule where
  id := "integration.rubi09_02Rule016TwoFunctionPowersReduction"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))))]
  independent := ["m", "n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int (-1)),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args [])]
  priority := 208135
  description := "RUBI 9.2 #16"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:16" "9 Miscellaneous/9.2 Piecewise linear functions.m#16"

/-- The heads `rubi09_02Rule016TwoFunctionPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule016TwoFunctionPowersReduction.heads : List HeadSemantics := [OSR.Heads.derivative, Heads.nowhereEqual, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #17 -/
def rubi09_02Rule017TwoFunctionPowersClosedForm : CalculusRule where
  id := "integration.rubi09_02Rule017TwoFunctionPowersClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.int (-1)))) (.var "m"))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "m")), (.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "n") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.int (-1))))])))
  independent := ["m", "n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .or (.nint (.var "n")) (.gt (.app2 .add (.var "n") (.int 1)) (.int 0)),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args [])]
  offCutComplex := [(.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.int (-1))))]
  priority := 208136
  description := "RUBI 9.2 #17"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:17" "9 Miscellaneous/9.2 Piecewise linear functions.m#17"

/-- The heads `rubi09_02Rule017TwoFunctionPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule017TwoFunctionPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1, OSR.Heads.derivative, Heads.nowhereEqual, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #18 -/
def rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction : CalculusRule where
  id := "integration.rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "n")) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "n")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int (-1)) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.var "n")) (.pow (.var "b") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.pow (.fn "u" (.args [(.var "x")])) (.var "n"))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))]
  independent := ["n", "a", "b"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 208137
  description := "RUBI 9.2 #18"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:18" "9 Miscellaneous/9.2 Piecewise linear functions.m#18"

/-- The heads `rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #19 -/
def rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction : CalculusRule where
  id := "integration.rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.var "n")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))]
  independent := ["n", "a", "b", "m"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int (-1)),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]
  priority := 208138
  description := "RUBI 9.2 #19"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:19" "9 Miscellaneous/9.2 Piecewise linear functions.m#19"

/-- The heads `rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.piecewiseLinear]

end

end OSR.Rubi
