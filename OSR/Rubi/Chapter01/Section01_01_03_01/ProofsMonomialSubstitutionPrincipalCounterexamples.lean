module

public import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsMonomialPowerRootForEveryExponent
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.SubstitutionDomain

/-! # A varying squared monomial can meet the cut at a nonreal point -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At `q = 2` and `x = i`, the input is `-1`, but the new variable takes the square root
of the varying base `x² = -1`. The constant power of `c = 1` does not affect this cut. -/
theorem rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable_not_holds_complex :
    ¬ rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable.heads .complex := by
  intro h
  let env : String → ℂ := rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample 2
  have hK : rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01Rule055BinomialPowerSubstitution, env, rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample, rootOfMonomialPower, scaledBinomialOfRoot]
  refine new_variable_defined_at h ⟨rfl, rfl, rfl⟩ rfl (g := rootOfMonomialPower) rfl ?_ (x := "x") rfl env hK Complex.I ?_ ?_ ?_
  · simp [rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable.heads, HeadInterpretation.Admits]
  · intro k hk
    simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [env, rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    exact .inl (by simp)
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01Rule055BinomialPowerSubstitution]
    read_rule
    norm_num [env, rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.cpow_one, hv]
    exact ⟨.inr ⟨2, by norm_num⟩, .inr ⟨1, by norm_num⟩⟩
  · simp only [rootOfMonomialPower]
    read_rule
    norm_num [env, rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.I_sq, Complex.cpow_neg_one,
      Complex.mem_slitPlane_iff]
    intro _ _ k hk
    exact two_inv_ne_int k (by simpa [one_div] using hk)

/-- At `q = 2` and `x = i`, the input is `-1`, but the new variable takes the square root
of the varying base `x² = -1`. The constant power of `c = 1` does not affect this cut. -/
theorem rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange_not_holds_complex :
    ¬ rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange.heads .complex := by
  intro h
  let env : String → ℂ := rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample 2
  have hK : rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange, rubi01_01_03_01Rule055BinomialPowerSubstitution, env, rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample, rootOfMonomialPower, scaledBinomialOfRoot]
  refine new_variable_defined_at h ⟨rfl, rfl, rfl⟩ rfl (g := rootOfMonomialPower) rfl ?_ (x := "x") rfl env hK Complex.I ?_ ?_ ?_
  · simp [rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange.heads, HeadInterpretation.Admits]
  · intro k hk
    simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [env, rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq]
    · exact .inl (by simp)
    · exact .inl (complexWithHeads_two_mul_inv_int _)
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange, rubi01_01_03_01Rule055BinomialPowerSubstitution]
    read_rule
    norm_num [env, rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.cpow_one, hv]
    exact ⟨.inr ⟨2, by norm_num⟩, .inr ⟨1, by norm_num⟩⟩
  · simp only [rootOfMonomialPower]
    read_rule
    norm_num [env, rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.I_sq, Complex.cpow_neg_one,
      Complex.mem_slitPlane_iff]
    intro _ _ k hk
    exact two_inv_ne_int k (by simpa [one_div] using hk)

/-- At `q = 2` and `x = i`, the input is `-1`, but the new variable takes the square root
of the varying base `x² = -1`. The constant power of `c = 1` does not affect this cut. -/
theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable_not_holds_complex :
    ¬ rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable.heads .complex := by
  intro h
  let env : String → ℂ := rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample 2
  have hK : rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution, env, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample, rootOfMonomialPower, scaledBinomialOfRoot]
  refine new_variable_defined_at h ⟨rfl, rfl, rfl⟩ rfl (g := rootOfMonomialPower) rfl ?_ (x := "x") rfl env hK Complex.I ?_ ?_ ?_
  · simp [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable.heads, HeadInterpretation.Admits]
  · intro k hk
    simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [env, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    exact .inl (by simp)
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution]
    read_rule
    norm_num [env, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.cpow_one, hv]
    exact ⟨.inr ⟨2, by norm_num⟩, .inr ⟨1, by norm_num⟩⟩
  · simp only [rootOfMonomialPower]
    read_rule
    norm_num [env, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.I_sq, Complex.cpow_neg_one,
      Complex.mem_slitPlane_iff]
    intro _ _ k hk
    exact two_inv_ne_int k (by simpa [one_div] using hk)

/-- At `q = 2` and `x = i`, the input is `-1`, but the new variable takes the square root
of the varying base `x² = -1`. The constant power of `c = 1` does not affect this cut. -/
theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange_not_holds_complex :
    ¬ rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange.heads .complex := by
  intro h
  let env : String → ℂ := rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample 2
  have hK : rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution, env, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample, rootOfMonomialPower, scaledBinomialOfRoot]
  refine new_variable_defined_at h ⟨rfl, rfl, rfl⟩ rfl (g := rootOfMonomialPower) rfl ?_ (x := "x") rfl env hK Complex.I ?_ ?_ ?_
  · simp [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange.heads, HeadInterpretation.Admits]
  · intro k hk
    simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [env, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq]
    · exact .inl (by simp)
    · exact .inl (complexWithHeads_two_mul_inv_int _)
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution]
    read_rule
    norm_num [env, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.cpow_one, hv]
    exact ⟨.inr ⟨2, by norm_num⟩, .inr ⟨1, by norm_num⟩⟩
  · simp only [rootOfMonomialPower]
    read_rule
    norm_num [env, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.I_sq, Complex.cpow_neg_one,
      Complex.mem_slitPlane_iff]
    intro _ _ k hk
    exact two_inv_ne_int k (by simpa [one_div] using hk)

end OSR.Rubi
