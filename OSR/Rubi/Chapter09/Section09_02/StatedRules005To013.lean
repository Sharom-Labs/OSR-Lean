module

public import OSR.Heads.Comparison
public import OSR.Heads.Derivative
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.2 Piecewise linear functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.2 #5 -/
def rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm : CalculusRule where
  id := "integration.rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.int 2))) (.int (-1))))
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))), (.int 0)]) (.args [])]
  offCutComplex := [(.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.int (-1))))]
  priority := 208124
  description := "RUBI 9.2 #5"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:5" "9 Miscellaneous/9.2 Piecewise linear functions.m#5"

/-- The heads `rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative, Heads.differByPositiveReal, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #6 -/
def rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm : CalculusRule where
  id := "integration.rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-2)) (.app1 .arctanh (.app2 .mul (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.int 2))) (.int (-1))))
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "above"⟩ "x" (.args [(.int 0), (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1))))]) (.args [])]
  offCutComplex := [(.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.int (-1))))]
  priority := 208125
  description := "RUBI 9.2 #6"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:6" "9 Miscellaneous/9.2 Piecewise linear functions.m#6"

/-- The heads `rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative, Heads.differByPositiveReal, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #9 -/
def rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm : CalculusRule where
  id := "integration.rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .root (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.int 2)) (.int (-1)))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.int 2)) (.app2 .root (.fn "u" (.args [(.var "x")])) (.int 2))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))))
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "above"⟩ "x" (.args [(.int 0), (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1))))]) (.args [])]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.int (-1)))))]
  priority := 208128
  description := "RUBI 9.2 #9"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:9" "9 Miscellaneous/9.2 Piecewise linear functions.m#9"

/-- The heads `rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative, Heads.differByPositiveReal, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #10 -/
def rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm : CalculusRule where
  id := "integration.rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:10"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.int 2)) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.int 2)) (.app2 .root (.fn "u" (.args [(.var "x")])) (.int 2))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))))
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))]) (.args []),
    .pred ⟨"osr1", "above"⟩ "x" (.args [(.int 0), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])))]) (.args [])]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.int (-1)))))]
  priority := 208129
  description := "RUBI 9.2 #10"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:10" "9 Miscellaneous/9.2 Piecewise linear functions.m#10"

/-- The heads `rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative, Heads.nowhereEqual, Heads.differByPositiveReal, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #12 -/
def rubi09_02Rule012TwoFunctionPowersReduction : CalculusRule where
  id := "integration.rubi09_02Rule012TwoFunctionPowersReduction"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.var "n")) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["m", "n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208131
  description := "RUBI 9.2 #12"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:12" "9 Miscellaneous/9.2 Piecewise linear functions.m#12"

/-- The heads `rubi09_02Rule012TwoFunctionPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule012TwoFunctionPowersReduction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.piecewiseLinear]

/-- RUBI 9.2 #13 -/
def rubi09_02Rule013TwoFunctionPowersReduction : CalculusRule where
  id := "integration.rubi09_02Rule013TwoFunctionPowersReduction"; legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "v" (.args [(.var "x")])) (.var "n"))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["m", "n"]
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 208132
  description := "RUBI 9.2 #13"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.2 Piecewise linear functions:13" "9 Miscellaneous/9.2 Piecewise linear functions.m#13"

/-- The heads `rubi09_02Rule013TwoFunctionPowersReduction` uses, with their registered meanings. -/
noncomputable def rubi09_02Rule013TwoFunctionPowersReduction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.piecewiseLinear]

end

end OSR.Rubi
