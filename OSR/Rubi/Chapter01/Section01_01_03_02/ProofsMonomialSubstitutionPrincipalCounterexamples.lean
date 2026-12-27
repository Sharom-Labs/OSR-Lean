module

public import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsMonomialPowerRootForEveryExponent
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.SubstitutionDomain

/-! # A varying squared monomial can meet the cut at a nonreal point -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At `q = 2` and `x = i`, the input is `-1`, but the new variable takes the square root
of the varying base `x² = -1`. The constant power of `c = 1` does not affect this cut. -/
theorem rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable_not_holds_complex :
    ¬ rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads .complex := by
  intro h
  let env : String → ℂ := rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample 2
  have hK : rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution, env, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample, rootOfMonomialPower, scaledBinomialOfRoot]
  refine new_variable_defined_at h ⟨rfl, rfl, rfl⟩ rfl (g := rootOfMonomialPower) rfl ?_ (x := "x") rfl env hK Complex.I ?_ ?_ ?_
  · simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads, HeadInterpretation.Admits]
  · intro k hk
    simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [env, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    exact .inl (by simp)
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution]
    read_rule
    norm_num [env, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.cpow_one, hv]
    exact ⟨.inr ⟨0, by norm_num⟩, .inr ⟨2, by norm_num⟩, .inr ⟨1, by norm_num⟩⟩
  · simp only [rootOfMonomialPower]
    read_rule
    norm_num [env, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.I_sq, Complex.cpow_neg_one,
      Complex.mem_slitPlane_iff]
    intro _ _ k hk
    exact two_inv_ne_int k (by simpa [one_div] using hk)

/-- At `q = 2` and `x = i`, the input is `-1`, but the new variable takes the square root
of the varying base `x² = -1`. The constant power of `c = 1` does not affect this cut. -/
theorem rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange_not_holds_complex :
    ¬ rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange.heads .complex := by
  intro h
  let env : String → ℂ := rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample 2
  have hK : rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution, env, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample, rootOfMonomialPower, scaledBinomialOfRoot]
  refine new_variable_defined_at h ⟨rfl, rfl, rfl⟩ rfl (g := rootOfMonomialPower) rfl ?_ (x := "x") rfl env hK Complex.I ?_ ?_ ?_
  · simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange.heads, HeadInterpretation.Admits]
  · intro k hk
    simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [env, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq]
    · exact .inl (by simp)
    · exact .inl (complexWithHeads_two_mul_inv_int _)
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution]
    read_rule
    norm_num [env, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.cpow_one, hv]
    exact ⟨.inr ⟨0, by norm_num⟩, .inr ⟨2, by norm_num⟩, .inr ⟨1, by norm_num⟩⟩
  · simp only [rootOfMonomialPower]
    read_rule
    norm_num [env, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.I_sq, Complex.cpow_neg_one,
      Complex.mem_slitPlane_iff]
    intro _ _ k hk
    exact two_inv_ne_int k (by simpa [one_div] using hk)

end OSR.Rubi
