module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules001To019
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmRatios
import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0, 3.2.2 #4, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.x rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.conditions rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.body rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.result rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.integrals
      rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.substs := by
  have K := L.pow
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (hc c h)
  simp [rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, TermIsDefined, exprValue, ConditionHolds] at hc
  simp only [rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff]
  simp [TermIsDefined, exprValue, Expr.closed]
  obtain ⟨hs, ⟨j, hn⟩, h0, hq, hr, ⟨k, hm⟩, ⟨j', hq'⟩, hb, hd⟩ := hc
  have i1 : (k : 𝕜) + j' + 1 = ((k + j' + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have i2 : (k : 𝕜) + j' + 2 = ((k + j' + 2 : ℤ) : 𝕜) := by push_cast; rfl
  simp only [mul_pow_mul_pow_eq_ratio_pow_int K hn hs, hm, hq', i2]
  refine ⟨fun _ => (env "b" * env "c" + -(env "a" * env "d")) ^ (k + j' + 1) * (env "g" * (env "b")⁻¹) ^ k *
      (env "i" * (env "d")⁻¹) ^ j',
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v h1 h2 hu hv hl hp => ?_⟩
  replace hu := K.ne_zero _ _ hu
  replace hv := K.ne_zero _ _ hv
  have hy := mul_ne_zero hu (inv_ne_zero hv)
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  rw [linear_eq_const_mul_linear_of_proportional v hb hq] at h1 ⊢
  rw [linear_eq_const_mul_linear_of_proportional v hd hr] at h2 ⊢
  have hg := left_ne_zero_of_mul (K.ne_zero _ _ h1)
  have hi := left_ne_zero_of_mul (K.ne_zero _ _ h2)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, hasStrictDerivAt_linear_div_linear _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [AssignmentsAgreeExceptAt] at hE
    simp only [hE, hm, hq', i1, K.pow_int, ne_eq, String.reduceEq, not_false_eq_true, and_true]
    exact ⟨⟨K.int_defined _ _ h0, hb, K.int_defined _ _ hg⟩, hd, K.int_defined _ _ hi⟩
  · rw [sub_mul_linear_ratio_eq_div hv, K.pow_int]
    exact ⟨⟨K.int_defined _ _ hy, ⟨hn ▸ K.int_defined _ _ hy, hl⟩, hp⟩, K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [sub_mul_linear_ratio_eq_div hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hv, zpow_ofNat]
    field_simp

/-- Rubi 4.17.3.0, 3.2.2 #8, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.x rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.conditions rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.body rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.result rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.integrals
      rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.substs := by
  have K := L.pow
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (hc c h)
  simp [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, TermIsDefined, exprValue, ConditionHolds] at hc
  simp only [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff]
  simp [TermIsDefined, exprValue, Expr.closed]
  obtain ⟨hs, ⟨j, hn⟩, -, h0, ⟨k, hm⟩, ⟨j', hq'⟩, hq, hd⟩ := hc
  have i1 : (j' : 𝕜) + 1 = ((j' + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have i2 : (k : 𝕜) + j' + 2 = ((k + j' + 2 : ℤ) : 𝕜) := by push_cast; rfl
  simp only [mul_pow_mul_pow_eq_ratio_pow_int K hn hs, hm, hq', i2]
  refine ⟨fun _ => (env "b" * env "c" + -(env "a" * env "d")) ^ (j' + 1) * (env "i" * (env "d")⁻¹) ^ j',
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v h1 h2 hu hv hl hp => ?_⟩
  replace hu := K.ne_zero _ _ hu
  replace hv := K.ne_zero _ _ hv
  have hy := mul_ne_zero hu (inv_ne_zero hv)
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  rw [linear_eq_const_mul_linear_of_proportional v hd hq] at h2 ⊢
  have hg := left_ne_zero_of_mul (K.ne_zero _ _ h2)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, hasStrictDerivAt_linear_div_linear _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [AssignmentsAgreeExceptAt] at hE
    simp only [hE, hq', i1, K.pow_int, ne_eq, String.reduceEq, not_false_eq_true, and_true]
    exact ⟨K.int_defined _ _ h0, hd, K.int_defined _ _ hg⟩
  · rw [sub_mul_linear_ratio_eq_div hv, linear_in_linear_ratio_eq_linear_div _ _ hv, K.pow_int]
    exact ⟨⟨K.int_defined _ _ (mul_ne_zero (mul_ne_zero h0 (K.ne_zero _ _ h1)) (inv_ne_zero hv)),
      ⟨hn ▸ K.int_defined _ _ hy, hl⟩, hp⟩, K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [sub_mul_linear_ratio_eq_div hv, linear_in_linear_ratio_eq_linear_div _ _ hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hv, zpow_ofNat]
    field_simp

/-- Rubi 4.17.3.0, 3.2.2 #9, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.x rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.body rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.result rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.integrals
      rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.substs := by
  have K := L.pow
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (hc c h)
  simp [rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, TermIsDefined, exprValue, ConditionHolds] at hc
  simp only [rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff]
  simp [TermIsDefined, exprValue, Expr.closed]
  obtain ⟨h0, ⟨k, hm⟩, ⟨j', hq'⟩⟩ := hc
  have i2 : (k : 𝕜) + j' + 2 = ((k + j' + 2 : ℤ) : 𝕜) := by push_cast; rfl
  simp only [hm, hq', i2]
  refine ⟨fun _ => env "b" * env "c" + -(env "a" * env "d"),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v h1 h2 hv hy hl hp => ?_⟩
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, hasStrictDerivAt_linear_div_linear _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [AssignmentsAgreeExceptAt] at hE
    simp [hE]
  · rw [sub_mul_linear_ratio_eq_div hv, linear_in_linear_ratio_eq_linear_div (env "f") _ hv, linear_in_linear_ratio_eq_linear_div (env "h") _ hv, K.pow_int]
    exact ⟨⟨⟨K.int_defined _ _ (mul_ne_zero (mul_ne_zero h0 (K.ne_zero _ _ h1)) (inv_ne_zero hv)),
      K.int_defined _ _ (mul_ne_zero (mul_ne_zero h0 (K.ne_zero _ _ h2)) (inv_ne_zero hv))⟩, ⟨hy, hl⟩, hp⟩,
      K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [sub_mul_linear_ratio_eq_div hv, linear_in_linear_ratio_eq_linear_div (env "f") _ hv, linear_in_linear_ratio_eq_linear_div (env "h") _ hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hv, zpow_ofNat]
    field_simp
/-- Rubi 4.17.3.0, 3.2.2 #10, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.x rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.conditions rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.body rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.result rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.integrals
      rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.substs := by
  have K := L.pow
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (hc c h)
  simp [rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, TermIsDefined, exprValue, ConditionHolds] at hc
  simp only [rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff]
  simp [TermIsDefined, exprValue, Expr.closed]
  obtain ⟨hs, ⟨j, hn⟩, h0, ⟨k, hm⟩, ⟨j', hq'⟩⟩ := hc
  have i2 : (k : 𝕜) + j' + 2 = ((k + j' + 2 : ℤ) : 𝕜) := by push_cast; rfl
  simp only [mul_pow_mul_pow_eq_ratio_pow_int K hn hs, hm, hq', i2]
  refine ⟨fun _ => env "b" * env "c" + -(env "a" * env "d"),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v h1 h2 hu hv hl hp => ?_⟩
  replace hu := K.ne_zero _ _ hu
  replace hv := K.ne_zero _ _ hv
  have hy := mul_ne_zero hu (inv_ne_zero hv)
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, hasStrictDerivAt_linear_div_linear _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [AssignmentsAgreeExceptAt] at hE
    simp [hE]
  · rw [sub_mul_linear_ratio_eq_div hv, linear_in_linear_ratio_eq_linear_div (env "f") _ hv, linear_in_linear_ratio_eq_linear_div (env "h") _ hv, K.pow_int]
    exact ⟨⟨⟨K.int_defined _ _ (mul_ne_zero (mul_ne_zero h0 (K.ne_zero _ _ h1)) (inv_ne_zero hv)),
      K.int_defined _ _ (mul_ne_zero (mul_ne_zero h0 (K.ne_zero _ _ h2)) (inv_ne_zero hv))⟩, ⟨hn ▸ K.int_defined _ _ hy, hl⟩, hp⟩,
      K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [sub_mul_linear_ratio_eq_div hv, linear_in_linear_ratio_eq_linear_div (env "f") _ hv, linear_in_linear_ratio_eq_linear_div (env "h") _ hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hv, zpow_ofNat]
    field_simp
theorem rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_real : rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.HoldsForAllExponents .real := rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_complex : rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_02Rule004TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_real : rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.HoldsForAllExponents .real := rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_complex : rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real : rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .real := rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex : rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_02Rule010TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_real : rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.HoldsForAllExponents .real := rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_complex : rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_02Rule011TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
