module

public import OSR.Heads.EllipticF
public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.1 (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.3.1 #8 -/
def rubi01_01_03_01Rule008OneOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_01Rule008OneOverBinomialExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0)]
  priority := 200975
  description := "Rubi 4.17.3.0 1.1.3.1 #8"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#8"

/-- The heads `rubi01_01_03_01Rule008OneOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule008OneOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.1.3.1 #9 -/
def rubi01_01_03_01Rule009OneOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_01Rule009OneOverBinomialExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0)]
  priority := 200976
  description := "Rubi 4.17.3.0 1.1.3.1 #9"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#9"

/-- The heads `rubi01_01_03_01Rule009OneOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule009OneOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.1.3.1 #10 -/
def rubi01_01_03_01Rule010OneOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_01Rule010OneOverBinomialExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-2))) (.pow (.int 4) (.int (-1)))),
    .gt (.var "n") (.int 0)]
  priority := 200977
  description := "Rubi 4.17.3.0 1.1.3.1 #10"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#10"

/-- The heads `rubi01_01_03_01Rule010OneOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule010OneOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.1.3.1 #11 -/
def rubi01_01_03_01Rule011OneOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_01Rule011OneOverBinomialExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-2))) (.pow (.int 4) (.int (-1)))),
    .gt (.var "n") (.int 0)]
  priority := 200978
  description := "Rubi 4.17.3.0 1.1.3.1 #11"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#11"

/-- The heads `rubi01_01_03_01Rule011OneOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule011OneOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.1 #53 -/
def rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b")]))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b")]))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.defined (.fn "s" (.args [(.var "a"), (.var "b")])),
    .ne (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 0)]
  priority := 200979
  description := "RUBI 1.1.3.1 #53"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:53" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#53"

/-- The heads `rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule012OneOverQuarticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.1 #54 -/
def rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)))]
  priority := 200980
  description := "RUBI 1.1.3.1 #54"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:54" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#54"

/-- The heads `rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.1 #56 -/
def rubi01_01_03_01Rule015OneOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_01Rule015OneOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2))),
    .or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.nint (.var "n"))]
  priority := 200982
  description := "RUBI 1.1.3.1 #56"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:56" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#56"

/-- The heads `rubi01_01_03_01Rule015OneOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule015OneOverBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.1 #57 -/
def rubi01_01_03_01Rule019OneOverSqrtCubicBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_01Rule019OneOverSqrtCubicBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:57"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.int 2) (.app2 .root (.int 3) (.int 2))) (.int 2))) (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x")))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "b"), (.var "a")]))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.var "x"))) (.app2 .mul (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.fn "r" (.args [(.var "b"), (.var "a")]))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.int (-1))))), (.app2 .add (.int (-7)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.app2 .root (.int 3) (.int 2))))])))
  independent := ["a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 0),
    .eq (.app2 .mul (.var "a") (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int 3))) (.app2 .mul (.var "b") (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 3))),
    .defined (.app1 .ln (.var "a")),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "b"), (.var "a")]))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.var "x"))) (.app2 .mul (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.int 2)) (.int (-1)))), (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.int 2)) (.int (-1))))]
  priority := 200983
  description := "RUBI 1.1.3.1 #57"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:57" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#57"

/-- The heads `rubi01_01_03_01Rule019OneOverSqrtCubicBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule019OneOverSqrtCubicBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.3.1 #58 -/
def rubi01_01_03_01Rule022OneOverSqrtCubicBinomialClosedForm : CalculusRule where
  id := "integration.rubi01_01_03_01Rule022OneOverSqrtCubicBinomialClosedForm"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:58"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.int 2))) (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x")))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "b"), (.var "a")]))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.var "x"))) (.app2 .mul (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.fn "r" (.args [(.var "b"), (.var "a")]))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.int (-1))))), (.app2 .add (.int (-7)) (.app2 .mul (.int 4) (.app2 .root (.int 3) (.int 2))))])))
  independent := ["a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 0),
    .eq (.app2 .mul (.var "a") (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int 3))) (.app2 .mul (.var "b") (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 3))),
    .defined (.app1 .ln (.app2 .mul (.int (-1)) (.var "a"))),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "b"), (.var "a")]))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.var "x"))) (.app2 .mul (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.int 2)) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.int 2)) (.int (-1))))]
  priority := 200984
  description := "RUBI 1.1.3.1 #58"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:58" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#58"

/-- The heads `rubi01_01_03_01Rule022OneOverSqrtCubicBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01Rule022OneOverSqrtCubicBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.ellipticF]

/-- RUBI 1.1.3.1 #67 -/
def rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0)]
  priority := 201027
  description := "RUBI 1.1.3.1 #67"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:67" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#67"

/-- The heads `rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.1 #68 -/
def rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0)]
  priority := 201028
  description := "RUBI 1.1.3.1 #68"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:68" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#68"

/-- The heads `rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.1 #69 -/
def rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-2))) (.pow (.int 4) (.int (-1)))),
    .gt (.var "n") (.int 0)]
  priority := 201029
  description := "RUBI 1.1.3.1 #69"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:69" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#69"

/-- The heads `rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.1 #70 -/
def rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:70"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-2))) (.pow (.int 4) (.int (-1)))),
    .gt (.var "n") (.int 0)]
  priority := 201030
  description := "RUBI 1.1.3.1 #70"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:70" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#70"

/-- The heads `rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

end

end OSR.Rubi
