module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.5 Inert trig functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.5 #17 -/
def rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205571
  description := "RUBI 4.7.5 #17"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:17" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#17"

/-- The heads `rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #18 -/
def rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205572
  description := "RUBI 4.7.5 #18"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:18" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#18"

/-- The heads `rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #21 -/
def rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205575
  description := "RUBI 4.7.5 #21"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:21" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#21"

/-- The heads `rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #22 -/
def rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:22"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205576
  description := "RUBI 4.7.5 #22"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:22" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#22"

/-- The heads `rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #24 -/
def rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.pow (.app1 .cos (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205578
  description := "RUBI 4.7.5 #24"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:24" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#24"

/-- The heads `rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #26 -/
def rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:26"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.pow (.app1 .sin (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")]))) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205580
  description := "RUBI 4.7.5 #26"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:26" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#26"

/-- The heads `rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #27 -/
def rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .sech (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205581
  description := "RUBI 4.7.5 #27"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:27" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#27"

/-- The heads `rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #28 -/
def rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .csch (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.int 2)))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")]))) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205582
  description := "RUBI 4.7.5 #28"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:28" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#28"

/-- The heads `rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #31 -/
def rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.var "n")) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2))))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205585
  description := "RUBI 4.7.5 #31"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:31" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#31"

/-- The heads `rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #32 -/
def rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.var "n")) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2))) (.pow (.var "x") (.int 2))))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205586
  description := "RUBI 4.7.5 #32"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:32" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#32"

/-- The heads `rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #33 -/
def rubi04_07_05Rule033FunctionOfCotSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule033FunctionOfCotSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:33"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205587
  description := "Rubi 4.17.3.0 4.7.5 #33"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#33"

/-- The heads `rubi04_07_05Rule033FunctionOfCotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule033FunctionOfCotSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #34 -/
def rubi04_07_05Rule034FunctionOfTanSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule034FunctionOfTanSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:34"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205588
  description := "Rubi 4.17.3.0 4.7.5 #34"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#34"

/-- The heads `rubi04_07_05Rule034FunctionOfTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule034FunctionOfTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #37 -/
def rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:37"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205593
  description := "RUBI 4.7.5 #37"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:37" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#37"

/-- The heads `rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #38 -/
def rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:38"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205594
  description := "RUBI 4.7.5 #38"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:38" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#38"

/-- The heads `rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #41 -/
def rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:41"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205597
  description := "RUBI 4.7.5 #41"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:41" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#41"

/-- The heads `rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #42 -/
def rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:42"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b"]
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205598
  description := "RUBI 4.7.5 #42"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:42" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#42"

/-- The heads `rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #47 -/
def rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:47"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205603
  description := "RUBI 4.7.5 #47"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:47" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#47"

/-- The heads `rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #48 -/
def rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:48"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .sech (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205604
  description := "RUBI 4.7.5 #48"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:48" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#48"

/-- The heads `rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #49 -/
def rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:49"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205605
  description := "RUBI 4.7.5 #49"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:49" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#49"

/-- The heads `rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #50 -/
def rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:50"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .csch (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205606
  description := "RUBI 4.7.5 #50"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:50" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#50"

/-- The heads `rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #53 -/
def rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:53"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .coth (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.var "x") (.var "n")) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .sinh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205609
  description := "RUBI 4.7.5 #53"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:53" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#53"

/-- The heads `rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #54 -/
def rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:54"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))])) (.pow (.app1 .tanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.var "x") (.var "n")) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cosh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int (-1)))))]
  independent := ["c", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205610
  description := "RUBI 4.7.5 #54"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:54" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#54"

/-- The heads `rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #59 -/
def rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:59"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 205613
  description := "Rubi 4.17.3.0 4.7.5 #59"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#59"

/-- The heads `rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #60 -/
def rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:60"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 205614
  description := "Rubi 4.17.3.0 4.7.5 #60"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#60"

/-- The heads `rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.5 #70 -/
def rubi04_07_05Rule070FunctionOfTanSubstitution : CalculusRule where
  id := "integration.rubi04_07_05Rule070FunctionOfTanSubstitution"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m:70"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205624
  description := "Rubi 4.17.3.0 4.7.5 #70"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#70"

/-- The heads `rubi04_07_05Rule070FunctionOfTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule070FunctionOfTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #66 -/
def rubi04_07_05Rule071FunctionTimesSinPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_05Rule071FunctionTimesSinPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .mul (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.pow (.int 2) (.int (-1)))))) (.var "m"))) (.pow (.pow (.app1 .sin (.app2 .mul (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.int 2) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sin (.app2 .mul (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.int 2) (.var "m")))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .mul (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.pow (.int 2) (.int (-1)))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "v0", "v1", "m"]
  conditions := [.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .ne (.var "v1") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 205625
  description := "RUBI 4.7.5 #66"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:66" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#66"

/-- The heads `rubi04_07_05Rule071FunctionTimesSinPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule071FunctionTimesSinPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #33 -/
def rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution : CalculusRule where
  id := "integration.rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:33"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205639
  description := "RUBI 4.7.5 #33"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:33" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#33"

/-- The heads `rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #34 -/
def rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution : CalculusRule where
  id := "integration.rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:34"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205640
  description := "RUBI 4.7.5 #34"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:34" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#34"

/-- The heads `rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #57 -/
def rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution : CalculusRule where
  id := "integration.rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:57"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 205641
  description := "RUBI 4.7.5 #57"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:57" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#57"

/-- The heads `rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #58 -/
def rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution : CalculusRule where
  id := "integration.rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:58"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))])))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 205642
  description := "RUBI 4.7.5 #58"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:58" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#58"

/-- The heads `rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution.heads : List HeadSemantics := []

/-- RUBI 4.7.5 #65 -/
def rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution : CalculusRule where
  id := "integration.rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:65"
  shape := .antiderivSubst; x := "x"
  body := (.fn "u" (.args [(.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.fn "u" (.args [(.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x"))]))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 205643
  description := "RUBI 4.7.5 #65"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:65" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#65"

/-- The heads `rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution` uses, with their registered meanings. -/
noncomputable def rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
