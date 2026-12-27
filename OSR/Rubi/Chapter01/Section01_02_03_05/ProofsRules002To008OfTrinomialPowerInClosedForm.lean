module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_02_03_05.StatedRules002To008
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.WeakerConditions
import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n2")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "a") (.int (-1))))
  independent := ["a", "b", "c", "d", "f", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f"))) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 5410
  description := "RUBI 1.2.3.5 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:3" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#3"

/-- integration.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "f") (.pow (.var "x") (.var "n2")))) (.app2 .mul (.var "g") (.pow (.var "x") (.var "n3")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "n2", "n3"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "n3") (.app2 .mul (.int 3) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "g")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2))) (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))))) (.int 0),
    .ne (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 5610
  description := "RUBI 1.2.3.5 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:6" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#6"

/-- integration.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n2")))) (.app2 .mul (.var "g") (.pow (.var "x") (.var "n3")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "f", "g", "n", "p", "n2", "n3"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "n3") (.app2 .mul (.int 3) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "g")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2))) (.int 1))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 5620
  description := "RUBI 1.2.3.5 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:7" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#7"

/-- integration.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "g") (.pow (.var "x") (.var "n3")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "g", "n", "p", "n2", "n3"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "n3") (.app2 .mul (.int 3) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "g")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2))) (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))))) (.int 0),
    .ne (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 5630
  description := "RUBI 1.2.3.5 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:8" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#8"

/-- integration.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n3")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "g", "n", "p", "n2", "n3"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "n3") (.app2 .mul (.int 3) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "g")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2))) (.int 1))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 5640
  description := "RUBI 1.2.3.5 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:9" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable [CharZero 𝕜]

theorem rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.body rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have coef1 := hcs (rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[2]!) (by simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "d"
  let B := 0
  let D := env "a"
  let T := fun y : 𝕜 => env "d"+(0)*y+(env "f")*y^2+(0)*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (env "d" * (env "b"*y + 2*env "c"*y^2))*coef1 - y^2*coef2)
    norm_num [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq]
    simp [A,B,D,T] at hp'
    convert hp' using 1
    funext w
    ring

theorem rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.body rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  have hn3 := hcs (rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[4]!) (by simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[5]!) (by simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(env "e")-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(env "e")*y+(env "f")*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq, hn3, h3n, Toolkit.zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 - y^2*coef2)
    norm_num [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq, hn3, h3n, Toolkit.zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.body rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  have hn3 := hcs (rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[4]!) (by simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[5]!) (by simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(0)-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(0)*y+(env "f")*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq, hn3, h3n, Toolkit.zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 - y^2*coef2)
    norm_num [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq, hn3, h3n, Toolkit.zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.body rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  have hn3 := hcs (rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[4]!) (by simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[5]!) (by simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(env "e")-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(env "e")*y+(0)*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq, hn3, h3n, Toolkit.zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 + y^2*coef2)
    norm_num [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq, hn3, h3n, Toolkit.zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.body rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  have hn3 := hcs (rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[4]!) (by simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[5]!) (by simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(0)-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(0)*y+(0)*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq, hn3, h3n, Toolkit.zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 + y^2*coef2)
    norm_num [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq, hn3, h3n, Toolkit.zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .real := rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .real

theorem rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .complex

theorem rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .real := rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .real

theorem rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .complex

theorem rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .real := rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .real

theorem rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .complex

theorem rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .real := rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .real

theorem rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .complex

theorem rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .real := rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .real

theorem rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.3.5 #2 when a ≠ 0 -/
def rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "f") (.pow (.var "x") (.var "n2")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "a") (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 7200
  description := "RUBI 1.2.3.5 #2 when a ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:2" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#2"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.3.5 #2** with `a ≠ 0`. -/
theorem rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.conditions rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.body rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "a" * env "e" + -1 * env "b" * env "d" * (env "n" * (env "p" + 1) + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h2 : env "a" * env "f" + -1 * env "c" * env "d" * (2 * env "n" * (env "p" + 1) + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkn2 : I.toInt? (env "n2") = some (2 * j) :=
    (I.toInt?_eq _ _).2 (by rw [hn2, hn]; push_cast; ring)
  have hk2n : I.toInt? (2 * env "n") = some (2 * j) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j)) ≠ 0) := by
    intro w h
    simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hkn, hkn2, hkp] at h
    refine ⟨fun hj => ?_, fun hq => ?_⟩ <;> tauto
  have hDG : ∀ w, (j < 0 → w ≠ 0) → (q < 0 → (env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j)) ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
    intro w h1 h2
    simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hkn, hk2n, hkp1, Toolkit.toInt_neg_one, ha]
    exact ⟨⟨h1, fun h => h1 (by omega)⟩, fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.result =
        env "d" * w * (env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j)) ^ (q + 1) *
          (env "a")⁻¹ := by
      intro w
      simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate, eval, hkn, hk2n, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.body =
        (env "d" + env "e" * t ^ j + env "f" * t ^ (2 * j)) * (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) ^ q := by
      simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate, eval, hkn, hkn2, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.result) =
        fun w => env "d" * w * (env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j)) ^ (q + 1) *
          (env "a")⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hx2 : t ≠ 0 ∨ 0 ≤ 2 * j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hu : (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have kA : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht.1 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have kB : ((2 * j : ℤ) : 𝕜) * t ^ (2 * j - 1) * t = ((2 * j : ℤ) : 𝕜) * t ^ (2 * j) := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ 2 * j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht.1 h)
          · exact Or.inr (by omega)
        rw [show t ^ (2 * j) = t ^ (2 * j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j))
        (env "b" * ((j : 𝕜) * t ^ (j - 1)) + env "c" * (((2 * j : ℤ) : 𝕜) * t ^ (2 * j - 1))) t :=
      (((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")).add
        ((hasDerivAt_zpow (2 * j) t hx2).const_mul (env "c"))
    refine ((((hasDerivAt_id' t).const_mul (env "d")).mul (HasDerivAt.comp t
      (hasDerivAt_zpow (q + 1) _ hu) hin)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) ^ q = V
    generalize t ^ (j - 1) = R1 at kA ⊢
    generalize t ^ (2 * j - 1) = R2 at kB ⊢
    generalize t ^ j = T1 at kA ⊢
    generalize t ^ (2 * j) = T2 at kB ⊢
    rw [hn, hp] at h1 h2
    push_cast at kB ⊢
    rw [mul_inv_eq_iff_eq_mul₀ ha]
    linear_combination (env "d" * ((q : 𝕜) + 1) * V * env "b") * kA +
      (env "d" * ((q : 𝕜) + 1) * V * env "c") * kB - (V * T1) * h1 - (V * T2) * h2

theorem rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .real :=
  rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
    _root_.OSR.Rubi.rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedForm
  _root_.OSR.Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm _root_.OSR.Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedForm _root_.OSR.Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedForm
  _root_.OSR.Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedForm _root_.OSR.Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The exponents ruled out by the order conditions. -/
theorem Section01_02_03_05.real_exponent_ne_zero_of_order_condition (p : ℝ) : (FieldInterpretation.real.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
    (FieldInterpretation.real.lt p (-1) → p + 1 ≠ 0) := by
  simp only [FieldInterpretation.real]
  exact ⟨fun h => ⟨h.ne', by positivity, by positivity⟩,
    fun h h0 => by linarith⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
    _root_.OSR.Rubi.rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedForm
  _root_.OSR.Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm _root_.OSR.Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedForm _root_.OSR.Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedForm
  _root_.OSR.Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedForm _root_.OSR.Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.5 #2: the integral of `(d + e x^n + f x^(2 n)) (a + b x^n + c x^(2 n))^p` has one term. -/
theorem rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.conditions
      rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.body
      rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha⟩ := hcs
  obtain ⟨⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hN, hN2⟩, hTi⟩, Or.inl ha⟩, ?_⟩
  refine ((((hasDerivAt_id' t).const_mul d).mul (Toolkit.hasDerivAt_pow_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hT0]
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = X at *
  have key : d * (a + b * X + c * X ^ 2 + (p + 1) * (b * (n * X) + c * (2 * n * X ^ 2))) = a *
    (d + e * X + f * X ^ 2) := by
    linear_combination -X * h1 - X ^ 2 * h2
  trans U * (d * (a + b * X + c * X ^ 2 + (p + 1) * (b * (n * X) + c * (2 * n * X ^ 2)))) / (a)
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real : rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex : rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 1.2.3.5 #3: the same with `e = 0`. -/
theorem rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions
      rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.body
      rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hN, hN2⟩, hTi⟩, Or.inl ha⟩, ?_⟩
  refine ((((hasDerivAt_id' t).const_mul d).mul (Toolkit.hasDerivAt_pow_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hT0]
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = X at *
  have key : d * (a + b * X + c * X ^ 2 + (p + 1) * (b * (n * X) + c * (2 * n * X ^ 2))) = a *
    (d + f * X ^ 2) := by
    linear_combination (b * d * X + 2 * c * d * X ^ 2) * h1 - X ^ 2 * h2
  trans U * (d * (a + b * X + c * X ^ 2 + (p + 1) * (b * (n * X) + c * (2 * n * X ^ 2)))) / (a)
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real : rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex : rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 1.2.3.5 #6: the integral of a cubic in `x^n` times `(a + b x^n + c x^(2 n))^p` has one term. -/
theorem rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions
      rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.body
      rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, rfl, -, h1, h2, ha, hn⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨ha, hn⟩⟩, ?_⟩
  refine ((((hasDerivAt_id' t).mul (((K.hasDerivAt_pow_div hN0).const_mul _).const_add _)).mul
    (Toolkit.hasDerivAt_pow_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  have ha1 : a ≠ 0 := fun h => ha (by rw [h]; ring)
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hT0]
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  have hx3 := Toolkit.pow_three_mul_eq_pow_cube combine hN0
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  rw [hx3]
  generalize P.pow t n = X at *
  have key : (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    (a + b * X + c * X ^ 2) + (a * e + -(b * d * (n * (p + 1) + 1))) * (n * X) *
    (a + b * X + c * X ^ 2) + (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    ((p + 1) * (b * (n * X) + c * (2 * n * X ^ 2))) = (a ^ 2 * (n + 1)) *
    (d + e * X + f * X ^ 2 + g * X ^ 3) := by
    linear_combination -X ^ 3 * h1 - X ^ 2 * h2
  trans U * ((a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    (a + b * X + c * X ^ 2) + (a * e + -(b * d * (n * (p + 1) + 1))) * (n * X) *
    (a + b * X + c * X ^ 2) + (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    ((p + 1) * (b * (n * X) + c * (2 * n * X ^ 2)))) / ((a ^ 2 * (n + 1)))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_real : rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_complex : rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- 1.2.3.5 #8: the same with `f = 0`. -/
theorem rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions
      rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.body
      rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, rfl, -, h1, h2, ha, hn⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨ha, hn⟩⟩, ?_⟩
  refine ((((hasDerivAt_id' t).mul (((K.hasDerivAt_pow_div hN0).const_mul _).const_add _)).mul
    (Toolkit.hasDerivAt_pow_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  have ha1 : a ≠ 0 := fun h => ha (by rw [h]; ring)
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hT0]
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  have hx3 := Toolkit.pow_three_mul_eq_pow_cube combine hN0
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  rw [hx3]
  generalize P.pow t n = X at *
  have key : (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    (a + b * X + c * X ^ 2) + (a * e + -(b * d * (n * (p + 1) + 1))) * (n * X) *
    (a + b * X + c * X ^ 2) + (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    ((p + 1) * (b * (n * X) + c * (2 * n * X ^ 2))) = (a ^ 2 * (n + 1)) * (d + e * X + g * X ^ 3) := by
    linear_combination -X ^ 3 * h1 + X ^ 2 * h2
  trans U * ((a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    (a + b * X + c * X ^ 2) + (a * e + -(b * d * (n * (p + 1) + 1))) * (n * X) *
    (a + b * X + c * X ^ 2) + (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    ((p + 1) * (b * (n * X) + c * (2 * n * X ^ 2)))) / ((a ^ 2 * (n + 1)))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_real : rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_complex : rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- 1.2.3.5 #7: the same with `e = 0`. -/
theorem rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions
      rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.body
      rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, rfl, -, h1, h2, ha, hn⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨ha, hn⟩⟩, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul d).mul
    (((K.hasDerivAt_pow_div hN0).const_mul _).neg.const_add _)).mul
      (Toolkit.hasDerivAt_pow_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  have ha1 : a ≠ 0 := fun h => ha (by rw [h]; ring)
  simp only [Pi.mul_apply, Pi.neg_apply]
  rw [K.pow_add_one p hT0]
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  have hx3 := Toolkit.pow_three_mul_eq_pow_cube combine hN0
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  rw [hx3]
  generalize P.pow t n = X at *
  have key : d * ((a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * (a + b * X + c * X ^ 2) +
    (-(b * (n * (p + 1) + 1))) * (n * X) * (a + b * X + c * X ^ 2) +
    (a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * ((p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2)))) = (a ^ 2 * (n + 1)) * (d + f * X ^ 2 + g * X ^ 3) := by
    linear_combination -X ^ 3 * h1 - X ^ 2 * h2
  trans U * (d * ((a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * (a + b * X + c * X ^ 2) +
    (-(b * (n * (p + 1) + 1))) * (n * X) * (a + b * X + c * X ^ 2) +
    (a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * ((p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2))))) / ((a ^ 2 * (n + 1)))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_real : rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_complex : rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- 1.2.3.5 #9: the same with `e = f = 0`. -/
theorem rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions
      rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.body
      rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, rfl, -, h1, h2, ha, hn⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨ha, hn⟩⟩, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul d).mul
    (((K.hasDerivAt_pow_div hN0).const_mul _).neg.const_add _)).mul
      (Toolkit.hasDerivAt_pow_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  have ha1 : a ≠ 0 := fun h => ha (by rw [h]; ring)
  simp only [Pi.mul_apply, Pi.neg_apply]
  rw [K.pow_add_one p hT0]
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  have hx3 := Toolkit.pow_three_mul_eq_pow_cube combine hN0
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  rw [hx3]
  generalize P.pow t n = X at *
  have key : d * ((a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * (a + b * X + c * X ^ 2) +
    (-(b * (n * (p + 1) + 1))) * (n * X) * (a + b * X + c * X ^ 2) +
    (a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * ((p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2)))) = (a ^ 2 * (n + 1)) * (d + g * X ^ 3) := by
    linear_combination -X ^ 3 * h1 + X ^ 2 * h2
  trans U * (d * ((a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * (a + b * X + c * X ^ 2) +
    (-(b * (n * (p + 1) + 1))) * (n * X) * (a + b * X + c * X ^ 2) +
    (a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * ((p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2))))) / ((a ^ 2 * (n + 1)))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real : rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex : rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedForm_holds_complex_integer_exponents : rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedForm, rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedForm_holds_complex : rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedForm, rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedForm_holds_real : rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedForm, rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedForm_holds_real_integer_exponents : rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedForm, rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_02_03_05Rule002TrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm_holds_complex_integer_exponents : rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm, rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm_holds_complex : rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm, rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm_holds_real : rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm, rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm_holds_real_integer_exponents : rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedForm, rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents
