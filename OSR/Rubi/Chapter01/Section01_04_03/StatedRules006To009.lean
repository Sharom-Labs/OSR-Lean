module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.4.3 Miscellaneous algebraic functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.4.3 #58 -/
def rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion : CalculusRule where
  id := "integration.rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.var "x"))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b")]))) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 3))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 3)))]
  priority := 203236
  description := "RUBI 1.4.3 #58"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:58" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#58"

/-- The heads `rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_04_03Rule006OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.heads : List HeadSemantics := []

/-- RUBI 1.4.3 #59 -/
def rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.var "x"))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b")]))) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "d", "f"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 3))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 3)))]
  priority := 203237
  description := "RUBI 1.4.3 #59"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:59" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#59"

/-- The heads `rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_04_03Rule007OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.4.3 #60 -/
def rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion : CalculusRule where
  id := "integration.rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.var "x"))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2)) (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 3)))]
  priority := 203238
  description := "RUBI 1.4.3 #60"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:60" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#60"

/-- The heads `rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_04_03Rule008OneOverProductOfCubicBinomialAndSqrtQuadraticExpansion.heads : List HeadSemantics := []

/-- RUBI 1.4.3 #61 -/
def rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.var "x"))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2)) (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "d", "f"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 3)))]
  priority := 203239
  description := "RUBI 1.4.3 #61"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:61" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#61"

/-- The heads `rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_04_03Rule009OneOverProductOfCubicBinomialAndSqrtQuadraticBinomialExpansion.heads : List HeadSemantics := []

end

end OSR.Rubi
