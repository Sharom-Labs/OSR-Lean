module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.1.2 (a+b x)^m (c+d x)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.1.2 #34 -/
def rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution : CalculusRule where
  id := "integration.rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:34"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")]))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")]))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int 3) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.app2 .mul (.int (-1)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 2)) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))),
    ("I2", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 0),
    .eq (.pow (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 3)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))),
    .ne (.fn "k" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 200071
  description := "RUBI 1.1.1.2 #34"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:34" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#34"

/-- The heads `rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution.heads : List HeadSemantics := []

/-- RUBI 1.1.1.2 #35 -/
def rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution : CalculusRule where
  id := "integration.rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:35"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")]))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")]))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int 3) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.var "x")) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")]))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))),
    ("I2", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 0),
    .eq (.pow (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 3)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))),
    .ne (.fn "k" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 200072
  description := "RUBI 1.1.1.2 #35"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:35" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#35"

/-- The heads `rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution.heads : List HeadSemantics := []

/-- RUBI 1.1.1.2 #36 -/
def rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution : CalculusRule where
  id := "integration.rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:36"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")]))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.app2 .mul (.int (-1)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 2)) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))),
    ("I2", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 0),
    .eq (.pow (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 3)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))),
    .ne (.fn "k" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 200073
  description := "RUBI 1.1.1.2 #36"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:36" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#36"

/-- The heads `rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.heads : List HeadSemantics := []

/-- RUBI 1.1.1.2 #37 -/
def rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution : CalculusRule where
  id := "integration.rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:37"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 3) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int 3) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")]))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.var "x")) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")]))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))),
    ("I2", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 0),
    .eq (.pow (.fn "r" (.args [(.var "b"), (.var "c"), (.var "a"), (.var "d")])) (.int 3)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))),
    .ne (.fn "k" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 200074
  description := "RUBI 1.1.1.2 #37"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:37" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#37"

/-- The heads `rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.heads : List HeadSemantics := []

end

end OSR.Rubi
