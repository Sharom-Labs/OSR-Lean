module

public import OSR.Heads.Derivative
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.5 Inert trig functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 4.7.5 #12 -/
def rubi04_07_05Rule012SinPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule012SinPowerRewriting"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:12"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))])) (.app2 .add (.app2 .mul (.var "c") (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))])) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))])) (.int (-1)))))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))])) (.var "f")) (.app2 .add (.app2 .mul (.var "c") (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))])) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))])) (.int (-1)))))) (.pow (.var "d") (.int (-1))))))) (.var "p")))]
  independent := ["a", "c", "d", "b", "e", "f", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "c") (.var "f")))) (.int 0),
    .rat (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205566
  description := "Rubi 4.17.3.0 4.7.5 #12"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#12"

/-- The heads `rubi04_07_05Rule012SinPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule012SinPowerRewriting.heads : List HeadSemantics := [OSR.Heads.denominator]

/-- RUBI 4.7.5 #13 -/
def rubi04_07_05Rule013PowerOfFunctionOfLinearRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule013PowerOfFunctionOfLinearRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:13"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int (-1)))) (.int (-1)))) (.app2 .mul (.var "p") (.fn "k" (.args [(.var "n")]))))) (.pow (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int (-1)))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int (-1)))) (.app2 .mul (.var "n") (.var "p"))))]
  independent := ["a", "c", "d", "p", "n"]
  conditions := [.nint (.var "n"),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.fn "k" (.args [(.var "n")]))]
  priority := 205567
  description := "RUBI 4.7.5 #13"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:13" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#13"

/-- The heads `rubi04_07_05Rule013PowerOfFunctionOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule013PowerOfFunctionOfLinearRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #14 -/
def rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:14"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.var "p"))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "n") (.var "p"))))]
  independent := ["a", "b", "c", "d", "p", "n"]
  conditions := [.int (.fn "k" (.args [(.var "n")])),
    .or (.int (.var "n")) (.or (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1))))) (.or (.nint (.var "p")) (.int (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1))))))),
    .or (.int (.var "n")) (.or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p")) (.gt (.var "a") (.int 0))))]
  priority := 205568
  description := "RUBI 4.7.5 #14"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:14" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#14"

/-- The heads `rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #15 -/
def rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205569
  description := "RUBI 4.7.5 #15"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:15" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#15"

/-- The heads `rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #16 -/
def rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")]))) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205570
  description := "RUBI 4.7.5 #16"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:16" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#16"

/-- The heads `rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #19 -/
def rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205573
  description := "RUBI 4.7.5 #19"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:19" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#19"

/-- The heads `rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #20 -/
def rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205574
  description := "RUBI 4.7.5 #20"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:20" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#20"

/-- The heads `rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #23 -/
def rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .sec (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205577
  description := "RUBI 4.7.5 #23"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:23" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#23"

/-- The heads `rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #25 -/
def rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .csc (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")]))) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205579
  description := "RUBI 4.7.5 #25"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:25" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#25"

/-- The heads `rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #29 -/
def rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:29"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.var "n")) (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205583
  description := "RUBI 4.7.5 #29"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:29" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#29"

/-- The heads `rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #30 -/
def rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:30"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.var "n")) (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2))))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205584
  description := "RUBI 4.7.5 #30"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:30" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#30"

/-- The heads `rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #1 -/
def rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluated : CalculusRule where
  id := "integration.rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "F" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "p")) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.fn "F" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "p")) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "q"))))]
  independent := ["a", "b", "p", "c", "d", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 205589
  description := "RUBI 4.7.5 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:1" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#1"

/-- The heads `rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #2 -/
def rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluated : CalculusRule where
  id := "integration.rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluated"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.fn "F" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "p")) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "q"))) (.pow (.fn "H" (.args [(.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))])) (.var "r")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.fn "F" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])) (.var "p")) (.pow (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "q"))) (.pow (.fn "H" (.args [(.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))])) (.var "r"))))]
  independent := ["a", "b", "p", "c", "d", "q", "e", "f", "r"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .int (.var "r"),
    .gt (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 205590
  description := "RUBI 4.7.5 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:2" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#2"

/-- The heads `rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluated.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #35 -/
def rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:35"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205591
  description := "RUBI 4.7.5 #35"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:35" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#35"

/-- The heads `rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #36 -/
def rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:36"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")]))) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205592
  description := "RUBI 4.7.5 #36"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:36" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#36"

/-- The heads `rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #39 -/
def rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:39"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205595
  description := "RUBI 4.7.5 #39"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:39" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#39"

/-- The heads `rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #40 -/
def rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:40"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205596
  description := "RUBI 4.7.5 #40"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:40" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#40"

/-- The heads `rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #43 -/
def rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:43"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205599
  description := "RUBI 4.7.5 #43"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:43" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#43"

/-- The heads `rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #44 -/
def rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:44"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .sec (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205600
  description := "RUBI 4.7.5 #44"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:44" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#44"

/-- The heads `rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #45 -/
def rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:45"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")]))) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205601
  description := "RUBI 4.7.5 #45"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:45" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#45"

/-- The heads `rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #46 -/
def rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:46"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .csc (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")]))) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205602
  description := "RUBI 4.7.5 #46"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:46" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#46"

/-- The heads `rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #51 -/
def rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:51"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.var "x") (.var "n")) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205607
  description := "RUBI 4.7.5 #51"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:51" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#51"

/-- The heads `rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #52 -/
def rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:52"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.var "x") (.var "n")) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205608
  description := "RUBI 4.7.5 #52"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:52" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#52"

/-- The heads `rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #55 -/
def rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion : CalculusRule where
  id := "integration.rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "d") (.pow (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))))
  result := (.app2 .add (.var "I1") (.app2 .mul (.var "d") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))),
    ("I2", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))))]
  independent := ["d", "c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205611
  description := "RUBI 4.7.5 #55"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:55" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#55"

/-- The heads `rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #56 -/
def rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion : CalculusRule where
  id := "integration.rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "d") (.pow (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))))
  result := (.app2 .add (.var "I1") (.app2 .mul (.var "d") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.fn "v" (.args [(.var "x")])))),
    ("I2", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))))]
  independent := ["d", "c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205612
  description := "RUBI 4.7.5 #56"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:56" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#56"

/-- The heads `rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #59 -/
def rubi04_07_05Rule064DerivativeOverFunctionClosedForm : CalculusRule where
  id := "integration.rubi04_07_05Rule064DerivativeOverFunctionClosedForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:59"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "y" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .mul (.var "q") (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "q")])) (.fn "y" (.args [(.var "x")])))))
  independent := ["q"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.fn "k" (.args [(.var "q")])) (.int 0)]
  priority := 205618
  description := "RUBI 4.7.5 #59"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:59" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#59"

/-- The heads `rubi04_07_05Rule064DerivativeOverFunctionClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule064DerivativeOverFunctionClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 4.7.5 #60 -/
def rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedForm : CalculusRule where
  id := "integration.rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:60"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")])))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")]))) (.int (-1))))
  result := (.app2 .mul (.var "q") (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "q")])) (.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")]))))))
  independent := ["q"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.fn "k" (.args [(.var "q")])) (.int 0)]
  priority := 205619
  description := "RUBI 4.7.5 #60"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:60" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#60"

/-- The heads `rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 4.7.5 #61 -/
def rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm : CalculusRule where
  id := "integration.rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:61"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "y" (.args [(.var "x")])) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.pow (.fn "y" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))
  independent := ["q", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 205620
  description := "RUBI 4.7.5 #61"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:61" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#61"

/-- The heads `rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule066DerivativeTimesFunctionPowerClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 4.7.5 #62 -/
def rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm : CalculusRule where
  id := "integration.rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:62"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "z" (.args [(.var "x")])))]) (.args [(.var "x")]))) (.pow (.pow (.fn "z" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m")))) (.int (-1)))) (.pow (.fn "y" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "z" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.app2 .mul (.pow (.fn "y" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "z" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))
  independent := ["q", "n", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205621
  description := "RUBI 4.7.5 #62"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:62" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#62"

/-- The heads `rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedForm.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 4.7.5 #63 -/
def rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int (-1)))) (.int (-1)))) (.app2 .mul (.var "p") (.fn "k" (.args [(.var "n")]))))) (.pow (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int (-1)))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.pow (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int (-1)))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "c", "d", "p", "n"]
  conditions := [.nint (.var "n"),
    .int (.var "p"),
    .ne (.fn "ff" (.args [(.var "c"), (.var "d")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.fn "k" (.args [(.var "n")]))]
  priority := 205622
  description := "RUBI 4.7.5 #63"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:63" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#63"

/-- The heads `rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #64 -/
def rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.var "p"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "c", "d", "p", "n"]
  conditions := [.int (.fn "k" (.args [(.var "n")])),
    .or (.int (.var "n")) (.or (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1))))) (.or (.nint (.var "p")) (.int (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1))))))),
    .or (.int (.var "n")) (.or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p")) (.gt (.var "a") (.int 0))))]
  priority := 205623
  description := "RUBI 4.7.5 #64"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:64" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#64"

/-- The heads `rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #83 -/
def rubi04_07_05Rule083FunctionOfTanSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule083FunctionOfTanSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:83"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .tan (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.int 2) (.int (-1)))))]))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.int 2) (.int (-1))))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205637
  description := "Rubi 4.17.3.0 4.7.5 #83"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#83"

/-- The heads `rubi04_07_05Rule083FunctionOfTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule083FunctionOfTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #72 -/
def rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution : CalculusRule where
  id := "integration.rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:72"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .tan (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.int 2) (.int (-1)))))]))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.int 2) (.int (-1))))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205644
  description := "RUBI 4.7.5 #72"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:72" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#72"

/-- The heads `rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
