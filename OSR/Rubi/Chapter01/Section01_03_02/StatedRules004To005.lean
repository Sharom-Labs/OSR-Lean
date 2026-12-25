module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.2 #4 -/
def rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution : CalculusRule where
  id := "integration.rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.app2 .add (.var "x") (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e"), (.var "c")])))])) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "x") (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e"), (.var "c")]))))) (.app2 .mul (.var "c") (.pow (.app2 .add (.var "x") (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e"), (.var "c")]))) (.int 2)))) (.app2 .mul (.var "d") (.pow (.app2 .add (.var "x") (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e"), (.var "c")]))) (.int 3)))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "x") (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e"), (.var "c")]))) (.int 4)))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e"), (.var "c")])))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "b")) (.var "c")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e"))) (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e"), (.var "c")])))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.var "c") (.int 2))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.app2 .mul (.int 16) (.var "a")) (.pow (.var "e") (.int 2)))) (.pow (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e"), (.var "c")])) (.int 2)))) (.app2 .mul (.app2 .add (.app2 .add (.pow (.var "d") (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "c")) (.var "d")) (.var "e"))) (.app2 .mul (.app2 .mul (.int 8) (.var "b")) (.pow (.var "e") (.int 2)))) (.pow (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e"), (.var "c")])) (.int 3)))) (.int 0)]
  priority := 203080
  description := "RUBI 1.3.2 #4"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:4" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#4"

/-- The heads `rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_03_02Rule004PolynomialTimesQuarticPowerSubstitution.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 1.3.2 #5 -/
def rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution : CalculusRule where
  id := "integration.rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.app2 .add (.var "x") (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e")])))])) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "x") (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e")]))))) (.app2 .mul (.var "d") (.pow (.app2 .add (.var "x") (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e")]))) (.int 3)))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "x") (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e")]))) (.int 4)))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e")])))))]
  independent := ["a", "b", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e"))) (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e")])))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int 16) (.var "a")) (.pow (.var "e") (.int 2)))) (.pow (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e")])) (.int 2)))) (.app2 .mul (.app2 .add (.pow (.var "d") (.int 3)) (.app2 .mul (.app2 .mul (.int 8) (.var "b")) (.pow (.var "e") (.int 2)))) (.pow (.fn "S" (.args [(.var "a"), (.var "d"), (.var "b"), (.var "e")])) (.int 3)))) (.int 0)]
  priority := 203081
  description := "RUBI 1.3.2 #5"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:5" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#5"

/-- The heads `rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution` uses, with their registered meanings. -/
noncomputable def rubi01_03_02Rule005PolynomialTimesQuarticPowerSubstitution.heads : List HeadSemantics := [Heads.isPolynomial]

end

end OSR.Rubi
