module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules001To033
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.app2 .add (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "g") (.pow (.var "x") (.var "n2"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "h") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 5150
  description := "RUBI 1.1.3.8 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:18" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p.m#18"

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable [CharZero 𝕜]

theorem rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.body rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[0]!) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨m, hm⟩ : ∃ m, I.toInt? (env "m") = some m := by
    cases h : I.toInt? (env "m") with
    | some m => exact ⟨m, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, h] at hf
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
  have coef1 := hcs (rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[1]!) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[2]!) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[4]!) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "e" + env "f"*y + env "g"*y^2
  have hh : env "h" ≠ 0 := by tauto
  have hA : (env "a"*env "c")*((m:𝕜)+1) ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
  have product (y : 𝕜) : env "a"*env "c"+(env "a"*env "d"+env "b"*env "c")*y+env "b"*env "d"*y^2 =
      (env "a"+env "b"*y)*(env "c"+env "d"*y) := by ring
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧ (m < 0 → env "h"*w ≠ 0) ∧ (p < 0 → env "a"+env "b"*w^n ≠ 0) ∧ (p < 0 → env "c"+env "d"*w^n ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hn2, hn, hm, hp, h2n, zpow_two_mul_eq_zpow_sq] at hw
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hn, hm1, hpp, h2n, zpow_two_mul_eq_zpow_sq, hinv, em]
    simp only [ne_eq, mul_eq_zero, not_or] at hw
    grind -ring
  · obtain ⟨ht,hx,hU,hV⟩ := domains.self_of_nhds
    have hp' := WeightedTrinomial.hasDerivAt_monomial_mul_trinomial_zpow t (env "a"*env "c") (env "a"*env "d"+env "b"*env "c") (env "b"*env "d") (env "h") (env "e")
      ((env "a"*env "c")*((m:𝕜)+1)) m n p (T (t^n)) hh hA
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by by_cases H : 0 ≤ m; exact Or.inr H; exact Or.inl (hx (by omega)))
      (by rw [product]; by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (mul_ne_zero (hU (by omega)) (hV (by omega))))
      (by
        dsimp only [T]
        let y := t^n
        linear_combination -y*coef1 - y^2*coef2)
    simp only [product, mul_zpow] at hp'
    norm_num [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate, eval, hn2, hn, hm, hp, hpp, hm1, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq]
    simp only [em]
    dsimp only [T] at hp'
    convert hp' using 1
    · funext w
      simp only [mul_inv_rev, mul_zpow]
      ring
    · simp only [mul_zpow]
      ring

theorem rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.Holds .real := rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents .real

theorem rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.Holds .complex := rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents .complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.app2 .add (.var "e") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n2"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "h") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "g", "h", "m", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 5160
  description := "RUBI 1.1.3.8 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:19" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p.m#19"

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable [CharZero 𝕜]

theorem rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.body rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[0]!) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨m, hm⟩ : ∃ m, I.toInt? (env "m") = some m := by
    cases h : I.toInt? (env "m") with
    | some m => exact ⟨m, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, h] at hf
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
  have coef1 := hcs (rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[1]!) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[2]!) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[4]!) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "e" + env "g"*y^2
  have hh : env "h" ≠ 0 := by tauto
  have hA : (env "a"*env "c")*((m:𝕜)+1) ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
  have product (y : 𝕜) : env "a"*env "c"+(env "a"*env "d"+env "b"*env "c")*y+env "b"*env "d"*y^2 =
      (env "a"+env "b"*y)*(env "c"+env "d"*y) := by ring
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧ (m < 0 → env "h"*w ≠ 0) ∧ (p < 0 → env "a"+env "b"*w^n ≠ 0) ∧ (p < 0 → env "c"+env "d"*w^n ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hn2, hn, hm, hp, h2n, zpow_two_mul_eq_zpow_sq] at hw
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hn, hm1, hpp, h2n, zpow_two_mul_eq_zpow_sq, hinv, em]
    simp only [ne_eq, mul_eq_zero, not_or] at hw
    grind -ring
  · obtain ⟨ht,hx,hU,hV⟩ := domains.self_of_nhds
    have hp' := WeightedTrinomial.hasDerivAt_monomial_mul_trinomial_zpow t (env "a"*env "c") (env "a"*env "d"+env "b"*env "c") (env "b"*env "d") (env "h") (env "e")
      ((env "a"*env "c")*((m:𝕜)+1)) m n p (T (t^n)) hh hA
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by by_cases H : 0 ≤ m; exact Or.inr H; exact Or.inl (hx (by omega)))
      (by rw [product]; by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (mul_ne_zero (hU (by omega)) (hV (by omega))))
      (by
        dsimp only [T]
        let y := t^n
        linear_combination env "e"*(env "a"*env "d"+env "b"*env "c")*y*coef1 - y^2*coef2)
    simp only [product, mul_zpow] at hp'
    norm_num [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate, eval, hn2, hn, hm, hp, hpp, hm1, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq]
    simp only [em]
    dsimp only [T] at hp'
    convert hp' using 1
    · funext w
      simp only [mul_inv_rev, mul_zpow]
      ring
    · simp only [mul_zpow]
      ring

theorem rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.Holds .real := rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents .real

theorem rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.Holds .complex := rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents .complex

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
   _root_.OSR.Rubi.rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm _root_.OSR.Rubi.rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.8 #18: the same with a factor `(h x)^m`. -/
theorem rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions
      rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.body
      rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨⟨ha, hc0⟩, hh⟩, hm⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hN2⟩, -, hA⟩, -, hC⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hh0 := left_ne_zero_of_mul hX0
  refine ⟨⟨⟨⟨hXi, hN, hAi⟩, hN, hCi⟩, Or.inl ⟨⟨⟨ha, hc0⟩, hh⟩, hm⟩⟩, ?_⟩
  refine (((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).const_mul e).mul
    (K.hasDerivAt_binomial_pow_div hN0 hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN0 hCi.self_of_nhds)).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0, K.pow_add_one m hX0, (Toolkit.pow_two_mul_eq_sq combine hN0).2]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) p = V
  generalize P.pow (h * t) m = W
  generalize P.pow t n = X at *
  have key : e * ((m + 1) * (a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X))) = (a * c * (m + 1)) * (e + f * X + g * X ^ 2) := by
    linear_combination -X * h1 - X ^ 2 * h2
  trans W * U * V * (e * ((m + 1) * (a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X)))) / (a * c * (m + 1))
  · generalize a + b * X = z at hA0 ⊢
    generalize c + d * X = w at hC0 ⊢
    field_simp
    ring
  · rw [key]
    field_simp

theorem rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real : rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex : rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 1.1.3.8 #19: the same with `f = 0`. -/
theorem rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions
      rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.body
      rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "h" = h, env "m" = m, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, -, ⟨⟨ha, hc0⟩, hh⟩, hm⟩ := hcs
  obtain ⟨⟨⟨hX, hN2⟩, hN, hA⟩, -, hC⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hh0 := left_ne_zero_of_mul hX0
  refine ⟨⟨⟨⟨hXi, hN, hAi⟩, hN, hCi⟩, Or.inl ⟨⟨⟨ha, hc0⟩, hh⟩, hm⟩⟩, ?_⟩
  refine (((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).const_mul e).mul
    (K.hasDerivAt_binomial_pow_div hN0 hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN0 hCi.self_of_nhds)).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0, K.pow_add_one m hX0, (Toolkit.pow_two_mul_eq_sq combine hN0).2]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) p = V
  generalize P.pow (h * t) m = W
  generalize P.pow t n = X at *
  have key : e * ((m + 1) * (a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X))) = (a * c * (m + 1)) * (e + g * X ^ 2) := by
    linear_combination e * (b * c + a * d) * X * h1 - X ^ 2 * h2
  trans W * U * V * (e * ((m + 1) * (a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X)))) / (a * c * (m + 1))
  · generalize a + b * X = z at hA0 ⊢
    generalize c + d * X = w at hC0 ⊢
    field_simp
    ring
  · rw [key]
    field_simp

theorem rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real : rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex : rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm_holds_complex_integer_exponents : rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "h") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm_holds_complex : rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "h") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm_holds_real : rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "h") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm_holds_real_integer_exponents : rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "h") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_08Rule032XPowerTimesTrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm_holds_complex_integer_exponents : rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "h") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm_holds_complex : rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "h") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm_holds_real : rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "h") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm_holds_real_integer_exponents : rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "h")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "h") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_08Rule033XPowerTimesBinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents
