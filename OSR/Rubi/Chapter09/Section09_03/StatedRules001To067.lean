module

public import OSR.Heads.Derivative
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.3 Miscellaneous integration rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.4 #1 -/
def rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.pow (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.var "c") (.var "x"))])))) (.var "n")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "A", "B", "C"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))))) (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)]
  priority := 208139
  description := "RUBI 9.4 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:1" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#1"

/-- The heads `rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.heads : List HeadSemantics := []

/-- RUBI 9.4 #2 -/
def rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.pow (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.var "c") (.var "x"))])))) (.var "n")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "A", "C"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)]
  priority := 208140
  description := "RUBI 9.4 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:2" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#2"

/-- The heads `rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.heads : List HeadSemantics := []

/-- RUBI 9.3 #6 -/
def rubi09_03Rule005DerivativeOverFunctionClosedForm : CalculusRule where
  id := "integration.rubi09_03Rule005DerivativeOverFunctionClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "y" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .mul (.var "q") (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "q")])) (.fn "y" (.args [(.var "x")])))))
  independent := ["q"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.fn "k" (.args [(.var "q")])) (.int 0)]
  priority := 208143
  description := "RUBI 9.3 #6"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:6" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#6"

/-- The heads `rubi09_03Rule005DerivativeOverFunctionClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule005DerivativeOverFunctionClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #7 -/
def rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm : CalculusRule where
  id := "integration.rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")])))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")]))) (.int (-1))))
  result := (.app2 .mul (.var "q") (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "q")])) (.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")]))))))
  independent := ["q"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.fn "k" (.args [(.var "q")])) (.int 0)]
  priority := 208144
  description := "RUBI 9.3 #7"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:7" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#7"

/-- The heads `rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #8 -/
def rubi09_03Rule007DerivativeTimesFunctionPowerClosedForm : CalculusRule where
  id := "integration.rubi09_03Rule007DerivativeTimesFunctionPowerClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "y" (.args [(.var "x")])) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.pow (.fn "y" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))
  independent := ["q", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int 0)]
  priority := 208145
  description := "RUBI 9.3 #8"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:8" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#8"

/-- The heads `rubi09_03Rule007DerivativeTimesFunctionPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule007DerivativeTimesFunctionPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #9 -/
def rubi09_03Rule008DerivativeTimesThreeFunctionPowersClosedForm : CalculusRule where
  id := "integration.rubi09_03Rule008DerivativeTimesThreeFunctionPowersClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "z" (.args [(.var "x")])))]) (.args [(.var "x")]))) (.pow (.pow (.fn "z" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m")))) (.int (-1)))) (.pow (.fn "y" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "z" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.pow (.fn "y" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.fn "z" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))
  independent := ["q", "n", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int 0)]
  priority := 208146
  description := "RUBI 9.3 #9"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:9" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#9"

/-- The heads `rubi09_03Rule008DerivativeTimesThreeFunctionPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule008DerivativeTimesThreeFunctionPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #14 -/
def rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "y" (.args [(.var "x")])))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "y" (.args [(.var "x")])))) (.var "n")))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "a", "b", "m", "c", "d", "n"]
  conditions := [.ne (.var "q") (.int 0)]
  priority := 208151
  description := "RUBI 9.3 #14"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:14" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#14"

/-- The heads `rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #15 -/
def rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "y" (.args [(.var "x")])))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "y" (.args [(.var "x")])))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.fn "y" (.args [(.var "x")])))) (.var "p")))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "a", "b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.ne (.var "q") (.int 0)]
  priority := 208152
  description := "RUBI 9.3 #15"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:15" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#15"

/-- The heads `rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #16 -/
def rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "y" (.args [(.var "x")])))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.fn "y" (.args [(.var "x")])))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.fn "y" (.args [(.var "x")])))) (.var "p"))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.fn "y" (.args [(.var "x")])))) (.var "q")))
  result := (.app2 .mul (.var "q1") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q1", "a", "b", "m", "c", "d", "n", "e", "f", "p", "g", "h", "q"]
  conditions := [.ne (.var "q1") (.int 0)]
  priority := 208153
  description := "RUBI 9.3 #16"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:16" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#16"

/-- The heads `rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #17 -/
def rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "q")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")])))),
    ("I2", (.pow (.var "x") (.var "n")))]
  substs := [("I2", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "a", "b", "n"]
  conditions := [.ne (.var "q") (.int 0)]
  priority := 208154
  description := "RUBI 9.3 #17"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:17" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#17"

/-- The heads `rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #18 -/
def rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "a", "b", "n", "p"]
  conditions := [.ne (.var "q") (.int 0)]
  priority := 208155
  description := "RUBI 9.3 #18"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:18" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#18"

/-- The heads `rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #63 -/
def rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:63"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.var "r") (.pow (.fn "y" (.args [(.var "x")])) (.var "m")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "r", "m", "a", "b", "n", "p"]
  conditions := [.ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208156
  description := "RUBI 9.3 #63"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:63" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#63"

/-- The heads `rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #19 -/
def rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.app2 .mul (.var "c") (.pow (.fn "y" (.args [(.var "x")])) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "q") (.int 0)]
  priority := 208157
  description := "RUBI 9.3 #19"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:19" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#19"

/-- The heads `rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #20 -/
def rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.fn "y" (.args [(.var "x")])) (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.app2 .mul (.var "c") (.pow (.fn "y" (.args [(.var "x")])) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "A", "B", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "q") (.int 0)]
  priority := 208158
  description := "RUBI 9.3 #20"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:20" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#20"

/-- The heads `rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #21 -/
def rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.fn "y" (.args [(.var "x")])) (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.fn "y" (.args [(.var "x")])) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "A", "B", "n", "a", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "q") (.int 0)]
  priority := 208159
  description := "RUBI 9.3 #21"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:21" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#21"

/-- The heads `rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #64 -/
def rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:64"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.var "r") (.pow (.fn "y" (.args [(.var "x")])) (.var "m")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.app2 .mul (.var "c") (.pow (.fn "y" (.args [(.var "x")])) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "r", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208160
  description := "RUBI 9.3 #64"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:64" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#64"

/-- The heads `rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #65 -/
def rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:65"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.var "r") (.pow (.fn "y" (.args [(.var "x")])) (.var "m")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.fn "y" (.args [(.var "x")])) (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.app2 .mul (.var "c") (.pow (.fn "y" (.args [(.var "x")])) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "r", "m", "A", "B", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208161
  description := "RUBI 9.3 #65"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:65" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#65"

/-- The heads `rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #66 -/
def rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:66"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.var "r") (.pow (.fn "y" (.args [(.var "x")])) (.var "m")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.fn "y" (.args [(.var "x")])) (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.fn "y" (.args [(.var "x")])) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "r", "m", "A", "B", "n", "a", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 208162
  description := "RUBI 9.3 #66"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:66" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#66"

/-- The heads `rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #22 -/
def rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:22"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q", "a", "b", "n", "m", "c", "d", "p"]
  conditions := [.ne (.var "q") (.int 0)]
  priority := 208163
  description := "RUBI 9.3 #22"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:22" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#22"

/-- The heads `rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #23 -/
def rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.fn "y" (.args [(.var "x")])) (.var "n")))) (.var "q")))
  result := (.app2 .mul (.var "q1") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  substs := [("I1", (.fn "y" (.args [(.var "x")])))]
  independent := ["q1", "a", "b", "n", "m", "c", "d", "p", "e", "f", "q"]
  conditions := [.ne (.var "q1") (.int 0)]
  priority := 208164
  description := "RUBI 9.3 #23"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:23" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#23"

/-- The heads `rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #24 -/
def rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm : CalculusRule where
  id := "integration.rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))
  result := (.app2 .mul (.app2 .mul (.var "q") (.pow (.var "F") (.fn "v" (.args [(.var "x")])))) (.pow (.app1 .ln (.var "F")) (.int (-1))))
  independent := ["q", "F"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.var "F") (.int 1),
    .defined (.app1 .ln (.var "F"))]
  priority := 208165
  description := "RUBI 9.3 #24"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:24" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#24"

/-- The heads `rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #25 -/
def rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.pow (.var "F") (.fn "v" (.args [(.var "x")]))))
  result := (.app2 .mul (.var "q") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.var "F") (.var "x"))))]
  substs := [("I1", (.fn "v" (.args [(.var "x")])))]
  independent := ["q", "m", "F"]
  conditions := [.ne (.var "q") (.int 0),
    .defined (.app2 .root (.var "F") (.int 2))]
  priority := 208166
  description := "RUBI 9.3 #25"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:25" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#25"

/-- The heads `rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #26 -/
def rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:26"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.app2 .mul (.fn "w" (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.fn "v" (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "p")))) (.var "m")))
  result := (.app2 .mul (.var "k") (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "p")))) (.var "m")))]
  substs := [("I1", (.app2 .mul (.fn "v" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")]))))]
  independent := ["k", "a", "b", "p", "m"]
  conditions := [.int (.var "p"),
    .ne (.var "k") (.int 0)]
  priority := 208167
  description := "RUBI 9.3 #26"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:26" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#26"

/-- The heads `rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #27 -/
def rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "q") (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "q")))) (.var "m"))) (.pow (.fn "v" (.args [(.var "x")])) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "p")) (.pow (.app2 .add (.var "r") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "p") (.pow (.app2 .add (.var "r") (.int 1)) (.int (-1))))))) (.var "m")))]
  substs := [("I1", (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "r") (.int 1))) (.fn "w" (.args [(.var "x")]))))]
  independent := ["k", "p", "q", "a", "b", "m", "r"]
  conditions := [.eq (.var "p") (.app2 .mul (.var "q") (.app2 .add (.var "r") (.int 1))),
    .ne (.var "r") (.int (-1)),
    .int (.app2 .mul (.var "p") (.pow (.app2 .add (.var "r") (.int 1)) (.int (-1)))),
    .ne (.var "k") (.int 0)]
  priority := 208168
  description := "RUBI 9.3 #27"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:27" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#27"

/-- The heads `rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #28 -/
def rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "q") (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "q")))) (.var "m"))) (.pow (.fn "v" (.args [(.var "x")])) (.var "r"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "s")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "p")) (.pow (.app2 .add (.var "r") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "p") (.pow (.app2 .add (.var "r") (.int 1)) (.int (-1))))))) (.var "m")))]
  substs := [("I1", (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "r") (.int 1))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .add (.var "s") (.int 1)))))]
  independent := ["k", "p", "q", "a", "b", "m", "r", "s"]
  conditions := [.eq (.app2 .mul (.var "p") (.app2 .add (.var "s") (.int 1))) (.app2 .mul (.var "q") (.app2 .add (.var "r") (.int 1))),
    .ne (.var "r") (.int (-1)),
    .int (.app2 .mul (.var "p") (.pow (.app2 .add (.var "r") (.int 1)) (.int (-1)))),
    .ne (.var "k") (.int 0)]
  priority := 208169
  description := "RUBI 9.3 #28"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:28" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#28"

/-- The heads `rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #29 -/
def rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:29"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "q") (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")])))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.app2 .mul (.var "b") (.pow (.fn "w" (.args [(.var "x")])) (.var "q")))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.var "k") (.var "p")) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.var "m")))]
  substs := [("I1", (.app2 .mul (.fn "v" (.args [(.var "x")])) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .add (.app2 .mul (.var "m") (.var "q")) (.int 1)))))]
  independent := ["k", "p", "q", "a", "b", "m"]
  conditions := [.eq (.app2 .add (.var "p") (.app2 .mul (.var "q") (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.int 1)))) (.int 0),
    .int (.var "p"),
    .int (.var "m"),
    .ne (.var "k") (.int 0)]
  priority := 208170
  description := "RUBI 9.3 #29"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:29" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#29"

/-- The heads `rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #30 -/
def rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:30"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "q") (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")])))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.app2 .mul (.var "b") (.pow (.fn "w" (.args [(.var "x")])) (.var "q")))) (.var "m"))) (.pow (.fn "v" (.args [(.var "x")])) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "k")) (.var "q")) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "q")))) (.var "m")))]
  substs := [("I1", (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.var "r")) (.int 1))) (.fn "w" (.args [(.var "x")]))))]
  independent := ["k", "p", "q", "a", "b", "m", "r"]
  conditions := [.eq (.app2 .add (.var "p") (.app2 .mul (.var "q") (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.var "r")) (.int 1)))) (.int 0),
    .int (.var "q"),
    .int (.var "m"),
    .ne (.var "k") (.int 0)]
  priority := 208171
  description := "RUBI 9.3 #30"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:30" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#30"

/-- The heads `rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #31 -/
def rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "q") (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")])))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.app2 .mul (.var "b") (.pow (.fn "w" (.args [(.var "x")])) (.var "q")))) (.var "m"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "s")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "k")) (.var "q")) (.pow (.app2 .add (.var "s") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "q") (.pow (.app2 .add (.var "s") (.int 1)) (.int (-1))))))) (.var "m")))]
  substs := [("I1", (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.int 1))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .add (.var "s") (.int 1)))))]
  independent := ["k", "p", "q", "a", "b", "m", "s"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.var "s") (.int 1))) (.app2 .mul (.var "q") (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.int 1)))) (.int 0),
    .ne (.var "s") (.int (-1)),
    .int (.app2 .mul (.var "q") (.pow (.app2 .add (.var "s") (.int 1)) (.int (-1)))),
    .int (.var "m"),
    .ne (.var "k") (.int 0)]
  priority := 208172
  description := "RUBI 9.3 #31"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:31" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#31"

/-- The heads `rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #32 -/
def rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.app2 .mul (.app2 .mul (.var "p") (.fn "w" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "q") (.fn "v" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")])))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))) (.app2 .mul (.var "b") (.pow (.fn "w" (.args [(.var "x")])) (.var "q")))) (.var "m"))) (.pow (.fn "v" (.args [(.var "x")])) (.var "r"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "s")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "k")) (.var "q")) (.pow (.app2 .add (.var "s") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "q") (.pow (.app2 .add (.var "s") (.int 1)) (.int (-1))))))) (.var "m")))]
  substs := [("I1", (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.var "r")) (.int 1))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .add (.var "s") (.int 1)))))]
  independent := ["k", "p", "q", "a", "b", "m", "r", "s"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.var "s") (.int 1))) (.app2 .mul (.var "q") (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.var "r")) (.int 1)))) (.int 0),
    .ne (.var "s") (.int (-1)),
    .int (.app2 .mul (.var "q") (.pow (.app2 .add (.var "s") (.int 1)) (.int (-1)))),
    .int (.var "m"),
    .ne (.var "k") (.int 0)]
  priority := 208173
  description := "RUBI 9.3 #32"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:32" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#32"

/-- The heads `rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 9.3 #34 -/
def rubi09_03Rule038FunctionOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule038FunctionOfLinearPowerSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:34"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))
  result := (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.fn "f" (.args [(.var "x")]))))]
  substs := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))))]
  independent := ["a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "b") (.int 0)]
  priority := 208175
  description := "RUBI 9.3 #34"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:34" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#34"

/-- The heads `rubi09_03Rule038FunctionOfLinearPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule038FunctionOfLinearPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 9.3 #35 -/
def rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:35"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))
  result := (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d"))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.fn "f" (.args [(.var "x")]))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)]
  priority := 208176
  description := "RUBI 9.3 #35"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:35" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#35"

/-- The heads `rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution.heads : List HeadSemantics := []

/-- RUBI 9.4 #9 -/
def rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting : CalculusRule where
  id := "integration.rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.pow (.fn "z" (.args [(.var "x")])) (.var "q"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.pow (.fn "z" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.pow (.fn "z" (.args [(.var "x")])) (.app2 .mul (.var "q") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.var "p")))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .mul (.var "n") (.var "p")))) (.pow (.fn "z" (.args [(.var "x")])) (.app2 .mul (.var "p") (.var "q")))))]
  independent := ["a", "m", "n", "q", "p"]
  conditions := [.nint (.var "p"),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 208177
  description := "RUBI 9.4 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:9" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#9"

/-- The heads `rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule040FunctionTimesPowerOfThreeFunctionPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 9.4 #10 -/
def rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting : CalculusRule where
  id := "integration.rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "w" (.args [(.var "x")])) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.var "p")))) (.pow (.fn "w" (.args [(.var "x")])) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "m", "n", "p"]
  conditions := [.nint (.var "p"),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 208178
  description := "RUBI 9.4 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:10" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#10"

/-- The heads `rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule041FunctionTimesPowerOfTwoFunctionPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 9.4 #11 -/
def rubi09_03Rule042FunctionTimesFunctionPowerRewriting : CalculusRule where
  id := "integration.rubi09_03Rule042FunctionTimesFunctionPowerRewriting"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "a") (.pow (.fn "v" (.args [(.var "x")])) (.var "m"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.var "p")))))]
  independent := ["a", "m", "p"]
  conditions := [.nint (.var "p"),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 208179
  description := "RUBI 9.4 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:11" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#11"

/-- The heads `rubi09_03Rule042FunctionTimesFunctionPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule042FunctionTimesFunctionPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 9.3 #43 -/
def rubi09_03Rule047FunctionOverBinomialUnevaluated : CalculusRule where
  id := "integration.rubi09_03Rule047FunctionOverBinomialUnevaluated"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208184
  description := "RUBI 9.3 #43"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:43" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#43"

/-- The heads `rubi09_03Rule047FunctionOverBinomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule047FunctionOverBinomialUnevaluated.heads : List HeadSemantics := []

/-- RUBI 9.3 #46 -/
def rubi09_03Rule050FunctionOverTrinomialRewriting : CalculusRule where
  id := "integration.rubi09_03Rule050FunctionOverTrinomialRewriting"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "n", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 208187
  description := "RUBI 9.3 #46"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:46" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#46"

/-- The heads `rubi09_03Rule050FunctionOverTrinomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule050FunctionOverTrinomialRewriting.heads : List HeadSemantics := []

/-- RUBI 9.3 #48 -/
def rubi09_03Rule052FunctionOfLinearSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule052FunctionOfLinearSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:48"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "f" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 208189
  description := "RUBI 9.3 #48"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:48" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#48"

/-- The heads `rubi09_03Rule052FunctionOfLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule052FunctionOfLinearSubstitution.heads : List HeadSemantics := []

/-- RUBI 9.3 #49 -/
def rubi09_03Rule053FunctionOfXPowerOverXSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule053FunctionOfXPowerOverXSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:49"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.pow (.app2 .mul (.var "c") (.var "x")) (.var "k"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "k") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .mul (.var "c") (.var "x")) (.var "k")))]
  independent := ["c", "k"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "k") (.int 0)]
  priority := 208190
  description := "RUBI 9.3 #49"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:49" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#49"

/-- The heads `rubi09_03Rule053FunctionOfXPowerOverXSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule053FunctionOfXPowerOverXSubstitution.heads : List HeadSemantics := []

/-- RUBI 9.3 #50 -/
def rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:50"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.pow (.var "x") (.var "k"))])) (.pow (.var "x") (.var "m")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "k") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "k") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.fn "f" (.args [(.var "x")]))))]
  substs := [("I1", (.pow (.var "x") (.var "k")))]
  independent := ["k", "m"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.app2 .mul (.int (-1)) (.int 1)),
    .int (.var "k"),
    .gt (.var "k") (.int 1),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "k") (.int (-1)))),
    .ne (.var "m") (.int 0)]
  priority := 208191
  description := "RUBI 9.3 #50"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:50" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#50"

/-- The heads `rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 9.3 #51 -/
def rubi09_03Rule055XPowerTimesFunctionSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule055XPowerTimesFunctionSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:51"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Fx" (.args [(.var "x")])))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.fn "Fx" (.args [(.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])))]))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))))]
  independent := ["m"]
  conditions := [.rat (.var "m"),
    .nint (.var "m")]
  priority := 208192
  description := "RUBI 9.3 #51"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:51" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#51"

/-- The heads `rubi09_03Rule055XPowerTimesFunctionSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule055XPowerTimesFunctionSubstitution.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 9.3 #56 -/
def rubi09_03Rule060OneOverBinomialInFunctionRewriting : CalculusRule where
  id := "integration.rubi09_03Rule060OneOverBinomialInFunctionRewriting"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "v" (.args [(.var "x")])) (.int 2))) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.const .pi)) (.app2 .mul (.app2 .mul (.int 4) (.var "k")) (.pow (.var "n") (.int (-1)))))) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.int (-1))))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .eq (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1))))]
  priority := 208197
  description := "RUBI 9.3 #56"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:56" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#56"

/-- The heads `rubi09_03Rule060OneOverBinomialInFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule060OneOverBinomialInFunctionRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.finiteSum]

/-- RUBI 9.3 #57 -/
def rubi09_03Rule061OneOverBinomialInFunctionRewriting : CalculusRule where
  id := "integration.rubi09_03Rule061OneOverBinomialInFunctionRewriting"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "v" (.args [(.var "x")])) (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "v" (.args [(.var "x")]))) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.const .pi)) (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.pow (.var "n") (.int (-1)))))) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.int (-1))))) (.int (-1))))]) (.args [(.int 1), (.var "n")])))]
  independent := ["a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .eq (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1))))]
  priority := 208198
  description := "RUBI 9.3 #57"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:57" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#57"

/-- The heads `rubi09_03Rule061OneOverBinomialInFunctionRewriting` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule061OneOverBinomialInFunctionRewriting.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit, OSR.Heads.finiteSum]

/-- RUBI 9.4 #21 -/
def rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated : CalculusRule where
  id := "integration.rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.fn "u" (.args [(.var "x")]))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "u" (.args [(.var "x")])) (.var "n")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "f" (.args [(.fn "u" (.args [(.var "x")]))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "u" (.args [(.var "x")])) (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208199
  description := "RUBI 9.4 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:21" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#21"

/-- The heads `rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule062PolynomialInFunctionOverBinomialInFunctionUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 9.3 #62 -/
def rubi09_03Rule067FunctionOfLinearPowerSubstitution : CalculusRule where
  id := "integration.rubi09_03Rule067FunctionOfLinearPowerSubstitution"; legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:62"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))
  result := (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.fn "f" (.args [(.var "x")]))))]
  substs := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))))]
  independent := ["a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "b") (.int 0)]
  priority := 208204
  description := "RUBI 9.3 #62"
  provenance := migratedListProvenance "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:62" "9 Miscellaneous/9.3 Miscellaneous integration rules.m#62"

/-- The heads `rubi09_03Rule067FunctionOfLinearPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi09_03Rule067FunctionOfLinearPowerSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
