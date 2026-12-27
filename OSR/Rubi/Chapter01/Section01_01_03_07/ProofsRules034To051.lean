module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules011To052
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.WeakerConditions
import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "g") (.pow (.var "x") (.var "n2")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "a") (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "c")) (.int 0)]
  priority := 5130
  description := "RUBI 1.1.3.7 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:16" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#16"

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable [CharZero 𝕜]

theorem rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.body rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[0]!) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have coef1 := hcs (rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[1]!) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[2]!) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[3]!) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "e" + env "f"*y + env "g"*y^2
  have hD : env "a"*env "c" ≠ 0 := mul_ne_zero den.1 den.2
  have product (y : 𝕜) : env "a"*env "c"+(env "a"*env "d"+env "b"*env "c")*y+env "b"*env "d"*y^2 =
      (env "a"+env "b"*y)*(env "c"+env "d"*y) := by ring
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a"+env "b"*w^n ≠ 0) ∧ (p < 0 → env "c"+env "d"*w^n ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq] at hw
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hn, hpp, hinv]
    grind -ring
  · obtain ⟨ht,hU,hV⟩ := domains.self_of_nhds
    have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a"*env "c") (env "a"*env "d"+env "b"*env "c")
      (env "b"*env "d") (env "e") 0 (env "a"*env "c") n p (T (t^n))
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by rw [product]; by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (mul_ne_zero (hU (by omega)) (hV (by omega))))
      hD (by
        dsimp only [T]
        let y := t^n
        linear_combination -y*coef1 - y^2*coef2)
    simp only [product, mul_zpow, zero_mul, add_zero] at hp'
    norm_num [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq]
    dsimp only [T] at hp'
    convert hp' using 1
    · funext w
      ring
    · ring

theorem rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.Holds .real := rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents .real

theorem rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.Holds .complex := rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents .complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n2")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "a") (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "g", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "c")) (.int 0)]
  priority := 5140
  description := "RUBI 1.1.3.7 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:17" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#17"

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable [CharZero 𝕜]

theorem rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.body rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[0]!) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have coef1 := hcs (rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[1]!) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[2]!) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions[3]!) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate])
  simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let T := fun y : 𝕜 => env "e" + env "g"*y^2
  have hD : env "a"*env "c" ≠ 0 := mul_ne_zero den.1 den.2
  have product (y : 𝕜) : env "a"*env "c"+(env "a"*env "d"+env "b"*env "c")*y+env "b"*env "d"*y^2 =
      (env "a"+env "b"*y)*(env "c"+env "d"*y) := by ring
  have domains : ∀ᶠ w in 𝓝 t, (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a"+env "b"*w^n ≠ 0) ∧ (p < 0 → env "c"+env "d"*w^n ≠ 0) := by
    filter_upwards [hF] with w hw
    norm_num [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq] at hw
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    norm_num [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate, Defined, eval, hn, hpp, hinv]
    grind -ring
  · obtain ⟨ht,hU,hV⟩ := domains.self_of_nhds
    have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a"*env "c") (env "a"*env "d"+env "b"*env "c")
      (env "b"*env "d") (env "e") 0 (env "a"*env "c") n p (T (t^n))
      (by by_cases H : 0 ≤ n; exact Or.inr H; exact Or.inl (ht (by omega)))
      (by rw [product]; by_cases H : 0 ≤ p; exact Or.inr H; exact Or.inl (mul_ne_zero (hU (by omega)) (hV (by omega))))
      hD (by
        dsimp only [T]
        let y := t^n
        linear_combination (env "e"*(env "a"*env "d"+env "b"*env "c")*y)*coef1 - y^2*coef2)
    simp only [product, mul_zpow, zero_mul, add_zero] at hp'
    norm_num [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq]
    dsimp only [T] at hp'
    convert hp' using 1
    · funext w
      ring
    · ring

theorem rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.Holds .real := rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents .real

theorem rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.Holds .complex := rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws_integer_exponents .complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
   _root_.OSR.Rubi.rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm _root_.OSR.Rubi.rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.7 #16: the integral of `(e + f x^n + g x^(2 n)) (a + b x^n)^p (c + d x^n)^p` has one
term. -/
theorem rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions
      rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.body
      rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha, hc0⟩ := hcs
  obtain ⟨⟨⟨hN, hN2⟩, -, hA⟩, -, hC⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hN, hAi⟩, hN, hCi⟩, Or.inl ⟨ha, hc0⟩⟩, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul e).mul (K.hasDerivAt_binomial_pow_div hN0 hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN0 hCi.self_of_nhds)).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0, (Toolkit.pow_two_mul_eq_sq combine hN0).2]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) p = V
  generalize P.pow t n = X at *
  have key : e * ((a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X))) = (a * c) * (e + f * X + g * X ^ 2) := by
    linear_combination -X * h1 - X ^ 2 * h2
  trans U * V * (e * ((a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X)))) / (a * c)
  · generalize a + b * X = z at hA0 ⊢
    generalize c + d * X = w at hC0 ⊢
    field_simp
    ring
  · rw [key]
    field_simp

theorem rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real : rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex : rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 1.1.3.7 #17: the same with `f = 0`. -/
theorem rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.conditions
      rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.body
      rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha, hc0⟩ := hcs
  obtain ⟨⟨hN2, hN, hA⟩, -, hC⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hN, hAi⟩, hN, hCi⟩, Or.inl ⟨ha, hc0⟩⟩, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul e).mul (K.hasDerivAt_binomial_pow_div hN0 hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN0 hCi.self_of_nhds)).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one p hC0, (Toolkit.pow_two_mul_eq_sq combine hN0).2]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) p = V
  generalize P.pow t n = X at *
  have key : e * ((a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X))) = (a * c) * (e + g * X ^ 2) := by
    linear_combination e * (b * c + a * d) * X * h1 - X ^ 2 * h2
  trans U * V * (e * ((a + b * X) * (c + d * X) + n * X * (p + 1) *
    (b * (c + d * X) + d * (a + b * X)))) / (a * c)
  · generalize a + b * X = z at hA0 ⊢
    generalize c + d * X = w at hC0 ⊢
    field_simp
    ring
  · rw [key]
    field_simp

theorem rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real : rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex : rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm_holds_complex_integer_exponents : rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm_holds_complex : rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm_holds_real : rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm_holds_real_integer_exponents : rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_07Rule050TrinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm_holds_complex_integer_exponents : rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm_holds_complex : rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm_holds_real : rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm_holds_real_integer_exponents : rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm, rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_07Rule051BinomialTimesTwoBinomialPowersClosedFormNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion.conditions rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion.body rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion.result rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨⟨⟨⟨-, H2⟩, -⟩, -⟩, H5, H6, H7, H8⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  replace H2 := H2.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 3 (by decide) (by norm_num))
  refine ⟨⟨⟨H10, H11⟩, ⟨(L.rootDefined_ofNat 3), H7, Or.inr H2⟩, H10, H11⟩, ⟨⟨⟨⟨H7,
      Or.inr H2⟩, (L.rootDefined_ofNat 3)⟩, ⟨H7, Or.inr H2⟩,
      mul_ne_zero (by norm_num) (pow_ne_zero _ ((L.pow_ne H2)))⟩, ⟨H7,
      Or.inr H2⟩,
      mul_ne_zero (by norm_num) (pow_ne_zero _ ((L.pow_ne H2)))⟩, ?_⟩
  have hx1 : P.pow (b * a⁻¹) 3⁻¹ ≠ 0 := (L.pow_ne H2)
  generalize I.root (a + b * x ^ 6) 2 = X1 at *
  generalize P.pow (b * a⁻¹) 3⁻¹ = X2 at *
  generalize I.root 3 2 = X3 at *
  field_simp
  ring

theorem rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion_holds_real : rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion.HoldsForAllExponents .real := rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion_holds_off_all_cuts : rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion.HoldsOffAllCuts .complex := rubi01_01_03_07Rule034QuarticBinomialOverSqrtBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

/-- RUBI 1.1.3.7 #7, with b a^(-1) > 0. -/
def rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "c"))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.var "c")))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 4)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 201365
  description := "RUBI 1.1.3.7 #7"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:7" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#7"

theorem rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionNondegenerate.conditions rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionNondegenerate.body rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionNondegenerate.result rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  refine ⟨⟨⟨⟨H4, Or.inr (L.powDefined_of_pos Hg1)⟩, H7, H8⟩, ⟨H4, Or.inr (L.powDefined_of_pos Hg1)⟩, H7, H8⟩,
      ⟨⟨⟨H4, Or.inr (L.powDefined_of_pos Hg1)⟩, ⟨H4, Or.inr (L.powDefined_of_pos Hg1)⟩,
      mul_ne_zero (by norm_num) ((L.pow_ne (L.powDefined_of_pos Hg1)))⟩, ⟨H4, Or.inr (L.powDefined_of_pos Hg1)⟩,
      ⟨H4, Or.inr (L.powDefined_of_pos Hg1)⟩, mul_ne_zero (by norm_num) ((L.pow_ne (L.powDefined_of_pos Hg1)))⟩,
      ?_⟩
  have hx1 : P.pow (b * a⁻¹) 4⁻¹ ≠ 0 := (L.pow_ne (L.powDefined_of_pos Hg1))
  generalize P.pow (b * a⁻¹) 4⁻¹ = X1 at *
  generalize I.root (a + b * x ^ 8) 2 = X2 at *
  field_simp
  ring

theorem rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionNondegenerate_holds_real : rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionNondegenerate_holds_complex : rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

