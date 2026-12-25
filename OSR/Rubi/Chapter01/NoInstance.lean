module

public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
public import OSR.Rubi.Chapter01.Section01_01_04_01.StatedRules001To015
public import OSR.Toolkit.NoInstance

@[expose] public section

/-! # Chapter 1: rules with no instance

One proof for each rule and domain of the chapter that `data/no-instance.tsv` lists. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

namespace OSR.Rubi

theorem rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution_no_real_instance : rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h2
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h2
  have h3 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h3
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h3
  have h4 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h4
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h4
  have h5 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h5
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h5
  obtain ⟨m, hm⟩ := h4
  obtain ⟨n, hn⟩ := h5
  rw [hm] at hn
  have e2 : 2 * env "p" = ((2 * n - m - 1 : ℤ) : ℝ) := by push_cast; linarith
  have l : -2 < 2 * n - m - 1 := by exact_mod_cast (show ((-2 : ℤ) : ℝ) < ((2 * n - m - 1 : ℤ) : ℝ) by rw [← e2]; push_cast; linarith)
  have u : 2 * n - m - 1 < 0 := by exact_mod_cast (show ((2 * n - m - 1 : ℤ) : ℝ) < ((0 : ℤ) : ℝ) by rw [← e2]; push_cast; linarith)
  have e3 : 2 * n - m - 1 = -1 := by omega
  rw [e3] at e2
  exact h3 (by push_cast at e2; linarith)

end OSR.Rubi

namespace OSR.Rubi

theorem rubi01_01_04_01Rule004PowerOfXPowerSumReduction_no_real_instance : rubi01_01_04_01Rule004PowerOfXPowerSumReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h2
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h2
  have h3 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h3
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h3
  nlinarith [mul_pos h1 h2]

end OSR.Rubi

/-! ### Conditions that contradict each other over ℂ as well -/

/-- An integer strictly between `-2` and `0`. -/
private theorem eq_neg_half_of_add_half_int_eq_int {p : ℂ} {m k : ℤ} (h1 : -1 < p.re) (h2 : p.re < 0)
    (h : p + ((m : ℂ) + 1) * 2⁻¹ = k) : p = -2⁻¹ := by
  have e : 2 * p = ((2 * k - m - 1 : ℤ) : ℂ) := by push_cast; linear_combination 2 * h
  have er : 2 * p.re = ((2 * k - m - 1 : ℤ) : ℝ) := by
    have := congrArg Complex.re e
    simpa only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.intCast_re] using this
  have l : -2 < 2 * k - m - 1 := by
    exact_mod_cast (show ((-2 : ℤ) : ℝ) < ((2 * k - m - 1 : ℤ) : ℝ) by
      rw [← er]; push_cast; linarith)
  have u : 2 * k - m - 1 < 0 := by
    exact_mod_cast (show ((2 * k - m - 1 : ℤ) : ℝ) < ((0 : ℤ) : ℝ) by
      rw [← er]; push_cast; linarith)
  have e3 : 2 * k - m - 1 = -1 := by omega
  rw [e3] at e
  push_cast at e
  linear_combination e / 2

private theorem complex_intValue_neg_one : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by simp)

private theorem complex_intValue_two : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by simp)

theorem OSR.Rubi.rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution_no_complex_instance :
    rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution.NoComplexInstance [] := by
  intro E _ env
  constructor <;> intro hc
  · simp [rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution, Condition.Holds, Defined, eval, intValue?_eq_some_iff, complex_intValue_neg_one, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation] at hc
    obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, h3, ⟨m, hm⟩, ⟨k, hk⟩, -⟩ := hc
    rw [hm] at hk
    exact h3 (eq_neg_half_of_add_half_int_eq_int h1 h2 hk)
  · simp [rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, intValue?_eq_some_iff, Complex.cpow_neg_one, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads] at hc
    obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, h3, ⟨m, hm⟩, ⟨k, hk⟩, -⟩ := hc
    rw [hm] at hk
    exact h3 (eq_neg_half_of_add_half_int_eq_int h1 h2 hk)

theorem OSR.Rubi.rubi01_01_04_01Rule004PowerOfXPowerSumReduction_no_complex_instance :
    rubi01_01_04_01Rule004PowerOfXPowerSumReduction.NoComplexInstance [] := by
  intro E _ env
  constructor <;> intro hc
  · simp [rubi01_01_04_01Rule004PowerOfXPowerSumReduction, Condition.Holds, Defined, eval, intValue?_eq_some_iff, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation] at hc
    obtain ⟨-, ⟨hj, h1⟩, -, ⟨-, h2⟩, -, h3⟩ := hc
    rw [hj] at h3
    nlinarith [mul_pos h1 h2]
  · simp [rubi01_01_04_01Rule004PowerOfXPowerSumReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, intValue?_eq_some_iff, Complex.cpow_neg_one, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads] at hc
    obtain ⟨-, ⟨hj, h1⟩, -, ⟨-, h2⟩, -, h3⟩ := hc
    rw [hj] at h3
    nlinarith [mul_pos h1 h2]
