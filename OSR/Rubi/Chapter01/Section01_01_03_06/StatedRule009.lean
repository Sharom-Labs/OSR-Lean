module

public import OSR.Heads.GCD
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.6 #37 -/
def rubi01_01_03_06Rule009XPowerTimesThreeBinomialPowersSubstitution : CalculusRule where
  id := "integration.rubi01_01_03_06Rule009XPowerTimesThreeBinomialPowersSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:37"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1))))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1))))))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1))))))) (.var "r"))))]
  substs := [("I1", (.pow (.var "x") (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")]))))]
  independent := ["m", "a", "b", "n", "p", "c", "d", "q", "e", "f", "r"]
  conditions := [.int (.var "n"), .int (.var "m"), .or (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (.ne (.var "n") (.int 0))]
  priority := 201299
  description := "RUBI 1.1.3.6 #37"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:37" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#37"

/-- The heads `rubi01_01_03_06Rule009XPowerTimesThreeBinomialPowersSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_06Rule009XPowerTimesThreeBinomialPowersSubstitution.heads : List HeadSemantics := [OSR.Heads.greatestCommonDivisor]

end

end OSR.Rubi
