module

public import OSR.Heads.GCD
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.2 (c x)^m (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.2 #87 -/
def rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:87"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")]))))]
  independent := ["m", "a", "b", "n", "p"]
  conditions := [.int (.var "n"), .int (.var "m"), .or (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (.ne (.var "n") (.int 0))]
  priority := 201047
  description := "RUBI 1.1.3.2 #87"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:87" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#87"

/-- The heads `rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution.heads : List HeadSemantics := [OSR.Heads.greatestCommonDivisor]

/-- RUBI 1.1.3.2 #88 -/
def rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:88"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int 2) (.var "n"))])) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int 2) (.var "n"))])) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int 2) (.var "n"))])) (.int (-1))))))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int 2) (.var "n"))])) (.int (-1))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int 2) (.var "n"))]))))]
  independent := ["m", "a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "n")),
    .gt (.app2 .mul (.int 2) (.var "n")) (.int 0),
    .int (.var "m"),
    .ne (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int 2) (.var "n"))])) (.int 1),
    .ne (.var "m") (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0)]
  priority := 201048
  description := "RUBI 1.1.3.2 #88"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:88" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#88"

/-- The heads `rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution.heads : List HeadSemantics := [OSR.Heads.greatestCommonDivisor]

end

end OSR.Rubi
