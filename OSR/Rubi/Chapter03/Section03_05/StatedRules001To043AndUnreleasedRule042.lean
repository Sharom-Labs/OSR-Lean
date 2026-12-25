module

public import OSR.Heads.Comparison
public import OSR.Heads.Derivative
public import OSR.Heads.PolyLog
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.5 Miscellaneous logarithms: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.5 #33 -/
def rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm : CalculusRule where
  id := "integration.rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:33"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")])))) (.int (-1)))) (.app1 .ln (.fn "v" (.args [(.var "x")]))))
  result := (.app2 .mul (.var "q") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))])))
  independent := ["q"]
  conditions := [.ne (.var "q") (.int 0)]
  priority := 203719
  description := "RUBI 3.5 #33"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.5 Miscellaneous logarithms:33" "3 Logarithms/3.5 Miscellaneous logarithms.m#33"

/-- The heads `rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.heads : List HeadSemantics := [OSR.Heads.polyLog, OSR.Heads.derivative]

/-- RUBI 3.5 #34 -/
def rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction : CalculusRule where
  id := "integration.rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.fn "u" (.args [(.var "x")]))))) (.app1 .ln (.fn "v" (.args [(.var "x")])))) (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")])))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "q") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.fn "u" (.args [(.var "x")])))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["a", "b", "q"]
  conditions := [.ne (.var "q") (.int 0),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0)]
  priority := 203720
  description := "RUBI 3.5 #34"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.5 Miscellaneous logarithms:34" "3 Logarithms/3.5 Miscellaneous logarithms.m#34"

/-- The heads `rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.heads : List HeadSemantics := [OSR.Heads.polyLog, OSR.Heads.derivative, OSR.Heads.differentiable]

/-- RUBI 3.5 #4 -/
def rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction : CalculusRule where
  id := "integration.rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args [])]
  priority := 203724
  description := "RUBI 3.5 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:4" "3 Logarithms/3.5 Miscellaneous logarithms.m#4"

/-- The heads `rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.derivative]

/-- RUBI 3.5 #5 -/
def rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction : CalculusRule where
  id := "integration.rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "n", "d", "e"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0)]
  priority := 203725
  description := "RUBI 3.5 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:5" "3 Logarithms/3.5 Miscellaneous logarithms.m#5"

/-- The heads `rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.derivative]

/-- RUBI 3.5 #6 -/
def rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction : CalculusRule where
  id := "integration.rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "c", "p", "n"]
  conditions := [.ne (.var "m") (.int (-1)),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0)]
  priority := 203726
  description := "RUBI 3.5 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:6" "3 Logarithms/3.5 Miscellaneous logarithms.m#6"

/-- The heads `rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.derivative]

/-- RUBI 3.5 #35 -/
def rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts : CalculusRule where
  id := "integration.rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:35"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "n")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "I1") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "n"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.int (-1)))))]
  independent := ["c", "n", "d", "e"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args [])]
  priority := 203727
  description := "RUBI 3.5 #35"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.5 Miscellaneous logarithms:35" "3 Logarithms/3.5 Miscellaneous logarithms.m#35"

/-- The heads `rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.derivative]

/-- RUBI 3.5 #36 -/
def rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts : CalculusRule where
  id := "integration.rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:36"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.app2 .add (.var "Px0") (.app2 .mul (.var "Px1") (.var "x"))) (.app2 .mul (.var "Px2") (.pow (.var "x") (.int 2)))) (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var "Qx2") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "I1") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.app2 .add (.var "Px0") (.app2 .mul (.var "Px1") (.var "x"))) (.app2 .mul (.var "Px2") (.pow (.var "x") (.int 2)))) (.var "n"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var "Qx2") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.app2 .add (.var "Px1") (.app2 .mul (.var "Px2") (.app2 .mul (.int 2) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "Px0") (.app2 .mul (.var "Px1") (.var "x"))) (.app2 .mul (.var "Px2") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["c", "Px0", "Px1", "Px2", "n", "Qx0", "Qx1", "Qx2"]
  conditions := []
  priority := 203728
  description := "RUBI 3.5 #36"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.5 Miscellaneous logarithms:36" "3 Logarithms/3.5 Miscellaneous logarithms.m#36"

/-- The heads `rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.heads : List HeadSemantics := []

/-- RUBI 3.5 #37 -/
def rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting : CalculusRule where
  id := "integration.rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P1" (.args [(.var "x")])) (.pow (.fn "Q1" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n")) (.app2 .mul (.fn "P1" (.args [(.var "x")])) (.pow (.fn "Q1" (.args [(.var "x")])) (.int (-1))))))]
  independent := ["a", "b", "c", "p", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P1" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q1" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203729
  description := "RUBI 3.5 #37"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.5 Miscellaneous logarithms:37" "3 Logarithms/3.5 Miscellaneous logarithms.m#37"

/-- The heads `rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 3.5 #38 -/
def rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated : CalculusRule where
  id := "integration.rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P1" (.args [(.var "x")])) (.pow (.fn "Q1" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "P1" (.args [(.var "x")])) (.pow (.fn "Q1" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n"))))]
  independent := ["a", "b", "c", "p", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P1" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q1" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203730
  description := "RUBI 3.5 #38"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.5 Miscellaneous logarithms:38" "3 Logarithms/3.5 Miscellaneous logarithms.m#38"

/-- The heads `rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 3.5 #39 -/
def rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:39"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.fn "g" (.args [(.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))))))
  result := (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.fn "f" (.args [(.var "x")]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.fn "g" (.args [(.var "x")])))))))]
  substs := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))))]
  independent := ["d", "e", "n", "a", "b"]
  conditions := [.int (.var "n"),
    .ne (.var "n") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203731
  description := "RUBI 3.5 #39"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.5 Miscellaneous logarithms:39" "3 Logarithms/3.5 Miscellaneous logarithms.m#39"

/-- The heads `rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule013FunctionOfLinearPowerTimesLinearInLogOfFunctionOfLinearPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 3.5 #25 -/
def rubi03_05Rule032LogOfFunctionReduction : CalculusRule where
  id := "integration.rubi03_05Rule032LogOfFunctionReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:25"
  shape := .antiderivRec; x := "x"
  body := (.app1 .ln (.fn "u" (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))]
  conditions := [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])]
  priority := 203750
  description := "RUBI 3.5 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:25" "3 Logarithms/3.5 Miscellaneous logarithms.m#25"

/-- The heads `rubi03_05Rule032LogOfFunctionReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule032LogOfFunctionReduction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.differentiable]

/-- RUBI 3.5 #26 -/
def rubi03_05Rule033LogOfFunctionOverLinearReduction : CalculusRule where
  id := "integration.rubi03_05Rule033LogOfFunctionOverLinearReduction"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0)]
  priority := 203751
  description := "RUBI 3.5 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:26" "3 Logarithms/3.5 Miscellaneous logarithms.m#26"

/-- The heads `rubi03_05Rule033LogOfFunctionOverLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule033LogOfFunctionOverLinearReduction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.differentiable]

/-- Rubi 4.17.3.0 3.5 #38 -/
def rubi03_05Rule038FunctionTimesLogOfFunctionByParts : CalculusRule where
  id := "integration.rubi03_05Rule038FunctionTimesLogOfFunctionByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:38"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.fn "u" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))]
  conditions := [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])]
  priority := 203756
  description := "Rubi 4.17.3.0 3.5 #38"
  provenance := releaseProvenance "3 Logarithms/3.5 Miscellaneous logarithms.m#38"

/-- The heads `rubi03_05Rule038FunctionTimesLogOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule038FunctionTimesLogOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.differentiable]

/-- RUBI 3.5 #44 -/
def rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution : CalculusRule where
  id := "integration.rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:44"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.app1 .ln (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "f" (.args [(.var "x")])))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))))]
  independent := ["a", "n"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "a") (.pow (.var "x") (.var "n")))]
  priority := 203760
  description := "RUBI 3.5 #44"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.5 Miscellaneous logarithms:44" "3 Logarithms/3.5 Miscellaneous logarithms.m#44"

/-- The heads `rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution` uses, with their registered meanings. -/
noncomputable def rubi03_05Rule043FunctionOfLogOfXPowerOverXSubstitution.heads : List HeadSemantics := []

/-- RUBI 3.5 #42 -/
def rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts : CalculusRule where
  id := "integration.rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:42"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.fn "u" (.args [(.var "x")]))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.var "I1")) (.app2 .mul (.int (-1)) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))]
  conditions := [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])]
  priority := 203764
  description := "RUBI 3.5 #42"
  provenance := migratedListProvenance "rubi:3 Logarithms/3.5 Miscellaneous logarithms:42" "3 Logarithms/3.5 Miscellaneous logarithms.m#42"

/-- The heads `rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts` uses, with their registered meanings. -/
noncomputable def rubi03_05UnreleasedRule042FunctionTimesLogOfFunctionByParts.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.differentiable]

end

end OSR.Rubi
