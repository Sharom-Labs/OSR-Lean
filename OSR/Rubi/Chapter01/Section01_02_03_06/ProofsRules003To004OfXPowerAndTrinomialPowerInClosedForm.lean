module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRules003To008
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "f") (.pow (.var "x") (.var "n2"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 5420
  description := "RUBI 1.2.3.6 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:3" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#3"

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable [CharZero 𝕜]

theorem rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.conditions rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.body rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨m, hm⟩ : ∃ m, I.toInt? (env "m") = some m := by
    cases h : I.toInt? (env "m") with
    | some m => exact ⟨m, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  have em := (I.toInt?_eq _ _).mp hm
  have hm1 : I.toInt? (env "m"+1) = some (m+1) :=
    (I.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have coef1 := hcs (rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[2]!) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[4]!) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "d" + env "e"*y + env "f"*y^2
  have hh : env "g" ≠ 0 := by tauto
  have hA : (env "a")*((m:𝕜)+1) ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧ (m < 0 → env "g"*w ≠ 0) ∧ (p < 0 → env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hm, hp, h2n, zpow_two_mul_eq_zpow_sq] at hw
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hm1, hpp, h2n, zpow_two_mul_eq_zpow_sq, hinv, em]
    simp only [ne_eq, mul_eq_zero, not_or] at hw
    grind -ring
  · obtain ⟨ht,hx,hq⟩ := domains.self_of_nhds
    have hp' := WeightedTrinomial.hasDerivAt_monomial_mul_trinomial_zpow t (env "a") (env "b") (env "c") (env "g") (env "d")
      ((env "a")*((m:𝕜)+1)) m n p (T (t^n)) hh hA
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by by_cases H : 0 ≤ m; exact Or.inr H; exact Or.inl (hx (by omega)))
      (by by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (hq (by omega)))
      (by
        dsimp only [T]
        let y := t^n
        linear_combination -y*coef1 - y^2*coef2)
    norm_num [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hm, hp, hpp, hm1, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq]
    simp only [em]
    dsimp only [T] at hp'
    convert hp' using 1
    funext w
    simp only [mul_inv_rev]
    ring

theorem rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .real := rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .real

theorem rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n2"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "f", "g", "m", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f"))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 5430
  description := "RUBI 1.2.3.6 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:4" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#4"

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable [CharZero 𝕜]

theorem rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.conditions rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.body rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨m, hm⟩ : ∃ m, I.toInt? (env "m") = some m := by
    cases h : I.toInt? (env "m") with
    | some m => exact ⟨m, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  have em := (I.toInt?_eq _ _).mp hm
  have hm1 : I.toInt? (env "m"+1) = some (m+1) :=
    (I.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have coef1 := hcs (rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[2]!) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[4]!) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "d" + env "f"*y^2
  have hh : env "g" ≠ 0 := by tauto
  have hA : (env "a")*((m:𝕜)+1) ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧ (m < 0 → env "g"*w ≠ 0) ∧ (p < 0 → env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hm, hp, h2n, zpow_two_mul_eq_zpow_sq] at hw
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hm1, hpp, h2n, zpow_two_mul_eq_zpow_sq, hinv, em]
    simp only [ne_eq, mul_eq_zero, not_or] at hw
    grind -ring
  · obtain ⟨ht,hx,hq⟩ := domains.self_of_nhds
    have hp' := WeightedTrinomial.hasDerivAt_monomial_mul_trinomial_zpow t (env "a") (env "b") (env "c") (env "g") (env "d")
      ((env "a")*((m:𝕜)+1)) m n p (T (t^n)) hh hA
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by by_cases H : 0 ≤ m; exact Or.inr H; exact Or.inl (hx (by omega)))
      (by by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (hq (by omega)))
      (by
        dsimp only [T]
        let y := t^n
        linear_combination (env "b"*env "d"*y + 2*env "c"*env "d"*y^2)*coef1 - ((m:𝕜)+1)*y^2*coef2)
    norm_num [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hm, hp, hpp, hm1, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq]
    simp only [em]
    dsimp only [T] at hp'
    convert hp' using 1
    funext w
    simp only [mul_inv_rev]
    ring

theorem rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .real := rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .real

theorem rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents .complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm _root_.OSR.Rubi.rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.6 #3: the integral of `(g x)^m (d + e x^n + f x^(2 n)) (a + b x^n + c x^(2 n))^p` has one
term. -/
theorem rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.conditions
      rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.body
      rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨ha, hg⟩, hm⟩ := hcs
  obtain ⟨⟨hX, hN, hN2⟩, -, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨⟨ha, hg⟩, hm⟩⟩, ?_⟩
  refine ((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).const_mul d).mul (Toolkit.hasDerivAt_pow_trinomial K hN0
    hN2.self_of_nhds hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hT0, K.pow_add_one m hX0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  generalize P.pow (g * t) m = W
  rw [(Toolkit.pow_two_mul_eq_sq combine hN0).2] at hT0 ⊢
  generalize P.pow t n = X at *
  have key : d * ((m + 1) * (a + b * X + c * X ^ 2) + (p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2))) = a * (m + 1) * (d + e * X + f * X ^ 2) := by
    linear_combination -X * h1 - X ^ 2 * h2
  trans W * U * (d * ((m + 1) * (a + b * X + c * X ^ 2) + (p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2)))) / (a * (m + 1))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real : rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex : rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 1.2.3.6 #4: the same with `e = 0`. -/
theorem rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.conditions
      rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.body
      rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨ha, hg⟩, hm⟩ := hcs
  obtain ⟨⟨hX, -⟩, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨⟨ha, hg⟩, hm⟩⟩, ?_⟩
  refine ((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).const_mul d).mul (Toolkit.hasDerivAt_pow_trinomial K hN0
    hN2.self_of_nhds hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hT0, K.pow_add_one m hX0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  generalize P.pow (g * t) m = W
  rw [(Toolkit.pow_two_mul_eq_sq combine hN0).2] at hT0 ⊢
  generalize P.pow t n = X at *
  have key : d * ((m + 1) * (a + b * X + c * X ^ 2) + (p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2))) = a * (m + 1) * (d + f * X ^ 2) := by
    linear_combination (b * d * X + 2 * c * d * X ^ 2) * h1 - (m + 1) * X ^ 2 * h2
  trans W * U * (d * ((m + 1) * (a + b * X + c * X ^ 2) + (p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2)))) / (a * (m + 1))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real : rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex : rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm_holds_complex_integer_exponents : rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm, rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm_holds_complex : rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm, rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm_holds_real : rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm, rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm_holds_real_integer_exponents : rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm, rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_06Rule003XPowerTimesTrinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm_holds_complex_integer_exponents : rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm, rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f"))) (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm_holds_complex : rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm, rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f"))) (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm_holds_real : rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm, rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f"))) (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm_holds_real_integer_exponents : rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm, rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f"))) (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h3 := h (.ne (.var "g") (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_06Rule004XPowerTimesBinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents
