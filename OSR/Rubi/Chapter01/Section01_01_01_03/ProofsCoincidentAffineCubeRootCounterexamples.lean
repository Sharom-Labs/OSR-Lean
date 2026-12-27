module

public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules001To025 -- shake: keep (older rule theorems are part of this layout entry)
public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules056To069AndVersion4_16Rule053 -- shake: keep (older rule theorems are part of this layout entry)
public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsVersion4_16Rules049To069 -- shake: keep (older rule theorems are part of this layout entry)
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SubstitutionDomain

/-! # Coincident affine factors make the cube-root closed forms singular -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- With `a = 0` and the other coefficients equal to `1`, the source is defined near `x = 1`,
but a determinant in a denominator of the result is zero. -/
theorem rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm_not_holds_complex : ¬rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm.HoldsForAllExponents .complex := by
  have K := PowerDerivativeLaws.complex
  have pd (z : ℂ) : (PowerExtension.complexWithHeads .none).powDefined z (3⁻¹) ↔ z ∈ Complex.slitPlane := complexWithHeads_powDefined_third_iff HeadInterpretation.none z
  have pd₂ (z : ℂ) : (PowerExtension.complexWithHeads .none).powDefined z (2 * 3⁻¹) ↔ z ∈ Complex.slitPlane := complexWithHeads_powDefined_two_thirds_iff HeadInterpretation.none z
  have pr (u p : ℂ) : (PowerExtension.complexWithHeads .none).pow u p = u ^ p := rfl
  have toInt (u : ℂ) : (FieldInterpretation.complex.withHeadInterpretation .none).toInt? u = intValue? u := rfl
  have near {a : ℂ} (ha : a + 1 ∈ Complex.slitPlane) : ∀ᶠ v in 𝓝 (1 : ℂ), a + v ∈ Complex.slitPlane :=
    (continuousAt_const.add continuousAt_id : ContinuousAt (fun v : ℂ => a + v) 1) (Complex.isOpen_slitPlane.mem_nhds ha)
  let env : String → ℂ := fun s => if s = "a" then 0 else 1
  refine not_holdsForAllExponents_of_result_not_defined rfl (x := "x") rfl env ?_ 1 ?_ ?_ ?_
  · constants_off_cuts [rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm, env, Complex.cpow_two]
  · norm_num [rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm, env, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · dsimp only [rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm]
    read_rule
    dsimp [env]
    simp only [Complex.cpow_neg_one, one_mul, toInt, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, intValue?_eq_some_iff, pd, pd₂, pr]
    filter_upwards [near (a := 0) (.inl (by simp)), near (a := 1) (.inl (by norm_num)), near (a := 1) (.inl (by norm_num))] with v h3 h4 h5
    have at3 : ∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → True) := exists_int_eq_neg_one trivial
    have pow_ne {u p : ℂ} (hu : u ∈ Complex.slitPlane) : u ^ p ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    exact ⟨⟨⟨.inl at3, h3⟩, .inl at3, h4⟩, .inl ⟨-1, by simp, fun _ => mul_ne_zero (mul_ne_zero (pow_ne h3) (pow_ne h4)) (Complex.slitPlane_ne_zero h5)⟩⟩
  · intro h
    dsimp only [rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm] at h
    read_rule at h
    simp only [Complex.cpow_neg_one, one_mul, toInt, inv_three_int_or_iff, intValue?_eq_some_iff, pd] at h
    dsimp [env] at h
    have hp : ¬ ∃ n : ℤ, (-1 : ℂ) = n ∧ 0 ≤ n := by
      rintro ⟨n, hn, hnonneg⟩
      have : (-1 : ℤ) = n := by exact_mod_cast hn
      omega
    norm_num [pr, inv_three_int_or_iff, pd, PowerExtension.complexWithHeads, Complex.cpow_two, Complex.cpow_neg_one, Complex.mem_slitPlane_iff, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, hp] at h

/-- With all six coefficients equal to `1`, the source is defined near `x = 1`,
but a determinant in a denominator of the result is zero. -/
theorem rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm_not_holds_complex : ¬rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm.HoldsForAllExponents .complex := by
  have K := PowerDerivativeLaws.complex
  have pd (z : ℂ) : (PowerExtension.complexWithHeads .none).powDefined z (3⁻¹) ↔ z ∈ Complex.slitPlane := complexWithHeads_powDefined_third_iff HeadInterpretation.none z
  have pr (u p : ℂ) : (PowerExtension.complexWithHeads .none).pow u p = u ^ p := rfl
  have toInt (u : ℂ) : (FieldInterpretation.complex.withHeadInterpretation .none).toInt? u = intValue? u := rfl
  have near {a : ℂ} (ha : a + 1 ∈ Complex.slitPlane) : ∀ᶠ v in 𝓝 (1 : ℂ), a + v ∈ Complex.slitPlane :=
    (continuousAt_const.add continuousAt_id : ContinuousAt (fun v : ℂ => a + v) 1) (Complex.isOpen_slitPlane.mem_nhds ha)
  let env : String → ℂ := fun _ => 1
  refine not_holdsForAllExponents_of_result_not_defined rfl (x := "x") rfl env ?_ 1 ?_ ?_ ?_
  · constants_off_cuts [rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm, env, Complex.cpow_two]
  · norm_num [rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm, env, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · dsimp only [rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm]
    read_rule
    dsimp [env]
    simp only [Complex.cpow_neg_one, one_mul, toInt, inv_three_int_or_iff, intValue?_eq_some_iff, pd, pr]
    filter_upwards [near (a := 1) (.inl (by simp)), near (a := 1) (.inl (by norm_num)), near (a := 1) (.inl (by norm_num))] with v h3 h4 h5
    have at3 : ∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → True) := exists_int_eq_neg_one trivial
    have pow_ne {u p : ℂ} (hu : u ∈ Complex.slitPlane) : u ^ p ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
    exact ⟨⟨⟨.inl at3, h3⟩, .inl at3, h5⟩, .inl ⟨-1, by simp, fun _ => mul_ne_zero (mul_ne_zero (Complex.slitPlane_ne_zero h4) (pow_ne h3)) (pow_ne h5)⟩⟩
  · intro h
    dsimp only [rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm] at h
    read_rule at h
    simp only [Complex.cpow_neg_one, one_mul, toInt, inv_three_int_or_iff, intValue?_eq_some_iff, pd] at h
    dsimp [env] at h
    have hp : ¬ ∃ n : ℤ, (-1 : ℂ) = n ∧ 0 ≤ n := by
      rintro ⟨n, hn, hnonneg⟩
      have : (-1 : ℤ) = n := by exact_mod_cast hn
      omega
    norm_num [pr, inv_three_int_or_iff, pd, PowerExtension.complexWithHeads, Complex.cpow_two, Complex.cpow_neg_one, Complex.mem_slitPlane_iff, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, hp] at h

/-- With `a = 0` and the other coefficients equal to `1`, the source is defined near `x = 1`,
but a determinant in a denominator of the result is zero. -/
theorem rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm_not_holds_complex : ¬rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm.HoldsForAllExponents .complex :=
  rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm_not_holds_complex


/-- With all six coefficients equal to `1`, the source is defined near `x = 1`,
but a determinant in a denominator of the result is zero. -/
theorem rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm_not_holds_complex : ¬rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm.HoldsForAllExponents .complex :=
  rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm_not_holds_complex


end OSR.Rubi
