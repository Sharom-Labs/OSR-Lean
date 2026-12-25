module

public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.2 (c x)^m (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.3.2 #35 -/
def rubi01_01_03_02Rule035XPowerOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_02Rule035XPowerOverBinomialExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.var "m"),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201062
  description := "Rubi 4.17.3.0 1.1.3.2 #35"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#35"

/-- The heads `rubi01_01_03_02Rule035XPowerOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule035XPowerOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.1.3.2 #36 -/
def rubi01_01_03_02Rule036XPowerOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_02Rule036XPowerOverBinomialExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.var "m"),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201063
  description := "Rubi 4.17.3.0 1.1.3.2 #36"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#36"

/-- The heads `rubi01_01_03_02Rule036XPowerOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule036XPowerOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.1.3.2 #37 -/
def rubi01_01_03_02Rule037XPowerOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_02Rule037XPowerOverBinomialExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.int (-1)) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-2))) (.pow (.int 4) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201064
  description := "Rubi 4.17.3.0 1.1.3.2 #37"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#37"

/-- The heads `rubi01_01_03_02Rule037XPowerOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule037XPowerOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.1.3.2 #38 -/
def rubi01_01_03_02Rule038XPowerOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_02Rule038XPowerOverBinomialExpansion"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-2))) (.pow (.int 4) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201065
  description := "Rubi 4.17.3.0 1.1.3.2 #38"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#38"

/-- The heads `rubi01_01_03_02Rule038XPowerOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule038XPowerOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.2 #89 -/
def rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:89"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.int 2) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .defined (.fn "r" (.args [(.var "a"), (.var "b")]))]
  priority := 201066
  description := "RUBI 1.1.3.2 #89"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:89" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#89"

/-- The heads `rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule039XSquaredOverQuarticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.2 #90 -/
def rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:90"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)))]
  priority := 201067
  description := "RUBI 1.1.3.2 #90"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:90" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#90"

/-- The heads `rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule040XSquaredOverQuarticBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.2 #92 -/
def rubi01_01_03_02Rule042XPowerOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_02Rule042XPowerOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:92"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2))),
    .or (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.nint (.var "n"))) (.nint (.var "m"))]
  priority := 201069
  description := "RUBI 1.1.3.2 #92"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:92" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#92"

/-- The heads `rubi01_01_03_02Rule042XPowerOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule042XPowerOverBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.2 #93 -/
def rubi01_01_03_02Rule043XPowerOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_02Rule043XPowerOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:93"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2))),
    .or (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.nint (.var "n"))) (.nint (.var "m"))]
  priority := 201070
  description := "RUBI 1.1.3.2 #93"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:93" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#93"

/-- The heads `rubi01_01_03_02Rule043XPowerOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule043XPowerOverBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.2 #94 -/
def rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:94"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2))))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.defined (.fn "s" (.args [(.var "b"), (.var "a")])),
    .ne (.fn "r" (.args [(.var "b"), (.var "a")])) (.int 0)]
  priority := 201072
  description := "RUBI 1.1.3.2 #94"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:94" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#94"

/-- The heads `rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule045XOverSqrtCubicBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.2 #95 -/
def rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:95"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.defined (.fn "s" (.args [(.var "b"), (.var "a")])),
    .ne (.fn "r" (.args [(.var "b"), (.var "a")])) (.int 0)]
  priority := 201073
  description := "RUBI 1.1.3.2 #95"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:95" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#95"

/-- The heads `rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion.heads : List HeadSemantics := []

/-- RUBI 1.1.3.2 #112 -/
def rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:112"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.var "m"),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201141
  description := "RUBI 1.1.3.2 #112"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:112" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#112"

/-- The heads `rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.2 #113 -/
def rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:113"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.var "m"),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201142
  description := "RUBI 1.1.3.2 #113"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:113" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#113"

/-- The heads `rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.2 #114 -/
def rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:114"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.int (-1)) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-2))) (.pow (.int 4) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201143
  description := "RUBI 1.1.3.2 #114"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:114" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#114"

/-- The heads `rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.2 #115 -/
def rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion : CalculusRule where
  id := "integration.rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:115"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-2))) (.pow (.int 4) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201144
  description := "RUBI 1.1.3.2 #115"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:115" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#115"

/-- The heads `rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.finiteSum]

end

end OSR.Rubi
