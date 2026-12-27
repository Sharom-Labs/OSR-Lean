module

public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules039To067AndVersion4_16Rules011To012WithPowersOfBinomialAndTrinomial
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules112To115AndUnreleasedRules119To120AndVersion4_16Rules011To084OfXPowerWithGeneralForms
public import OSR.Rubi.Chapter01.Section01_02_03_05.ProofsRules002To008OfTrinomialPowerInClosedForm
public import OSR.Toolkit.RuleApplicability
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Checks of rules (trinomial products, section 1.2.3): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

open OSR OSR.Calculus OSR.Toolkit Filter Topology

variable [CharZero 𝕜]

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.body Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have coef1 := hcs (Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[2]!) (by simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "d"
  let B := 0
  let D := env "a"
  let T := fun y : 𝕜 => env "d"+(0)*y+(env "f")*y^2+(0)*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (env "d" * (env "b"*y + 2*env "c"*y^2))*coef1 - y^2*coef2)
    norm_num [Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq]
    simp [A,B,D,T] at hp'
    convert hp' using 1
    funext w
    ring

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.body Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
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
  have coef1 := hcs (Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[4]!) (by simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[5]!) (by simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(env "e")-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(env "e")*y+(env "f")*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 - y^2*coef2)
    norm_num [Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.body Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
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
  have coef1 := hcs (Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[4]!) (by simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[5]!) (by simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(0)-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(0)*y+(env "f")*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 - y^2*coef2)
    norm_num [Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.body Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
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
  have coef1 := hcs (Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[4]!) (by simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.conditions[5]!) (by simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(env "e")-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(env "e")*y+(0)*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 + y^2*coef2)
    norm_num [Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.body Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[0]!) (by simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn2
  have hn3 := hcs (Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[1]!) (by simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, h] at hf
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
  have coef1 := hcs (Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[3]!) (by simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[4]!) (by simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at coef2
  have den := hcs (Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.conditions[5]!) (by simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate])
  simp [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(0)-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(0)*y+(0)*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn2, hn, hp, h2n, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, zpow_two_mul_eq_zpow_sq]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.hasDerivAt_linear_mul_trinomial_zpow t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 + y^2*coef2)
    norm_num [Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, zpow_two_mul_eq_zpow_sq, hn3, h3n, zpow_three_mul_eq_cube]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .real := Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds .real

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := Rubi.rubi01_02_03_05Rule003BinomialTimesTrinomialPowerClosedFormNondegenerate_holds .complex

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .real := Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds .real

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := Rubi.rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds .complex

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .real := Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds .real

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := Rubi.rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds .complex

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .real := Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds .real

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := Rubi.rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormNondegenerate_holds .complex

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .real := Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds .real

theorem _root_.OSR.Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents_second_proof : Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate.Holds .complex := Rubi.rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormNondegenerate_holds .complex

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="e1" ∨ s="e2" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting := Rubi.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="e1" ∨ s="e2" ∨ s="m" ∨ s="n" ∨ s="n2" ∨ s="non2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting := Rubi.rubi01_02_03_04Rule115XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

end OSR.Toolkit
