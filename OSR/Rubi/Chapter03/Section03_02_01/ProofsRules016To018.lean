module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025
public import OSR.Toolkit.LinearCombination
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRules002To007OfPowerOfLinearInLogOfTwoLinearPowers -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRules014To015OfLinearPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_01.ProofsRules019To025OfLinearPower -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.1: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.x rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.body rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.result rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.integrals
        rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have hm := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hb := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 9) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0 hm hq hb
  obtain ⟨k, hm⟩ := hm
  have i1 : (k : 𝕂) + 1 = ((k + 1 : ℤ) : 𝕂) := by push_cast; rfl
  have i2 : (k : 𝕂) + 2 = ((k + 2 : ℤ) : 𝕂) := by push_cast; rfl
  refine ⟨fun _ => ((env "b") * (env "c") + -((env "a") * (env "d"))) ^ (k + 1) * ((env "g") *
      ((env "b"))⁻¹) ^ k, fun v => ((env "a") + (env "b") * v) * ((env "c") + (env "d") * v)⁻¹,
      fun v hF => ?_⟩
  simp only [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  rw [hm] at hF ⊢
  obtain ⟨k₁, ⟨⟨hu, k₂⟩, k₃⟩, k₄⟩ := hF
  have hf : (env "f") + (env "g") * v = (env "g") * ((env "b"))⁻¹ * ((env "a") + (env "b") * v) :=
      by field_simp; linear_combination hq
  have h1 := L.pow.ne_zero _ _ k₁
  rw [hf] at h1
  have hW := right_ne_zero_of_mul h1
  have hg := left_ne_zero_of_mul h1
  have hy : (env "b") + -((env "d") * (((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹)) = ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ := by field_simp; ring
  have hy0 : ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hu)
  have hder : HasStrictDerivAt (fun v => ((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹) (((env "b") * (env "c") + -((env "a") * (env "d"))) * (((env "c") +
      (env "d") * v) ^ 2)⁻¹) v := by
    refine ((hasStrictDerivAt_affine _ _ v).fun_mul
      (show HasStrictDerivAt (fun v => ((env "c") + (env "d") * v)⁻¹) (-(((env "c") +
          (env "d") * v) ^ 2)⁻¹ * (env "d")) v from
        (hasStrictDerivAt_inv hu).comp v (hasStrictDerivAt_affine _ _ v))).congr_deriv ?_
    field_simp; ring
  rw [hy]
  simp only [i2, L.pow.pow_int]
  refine ⟨hasDerivAt_const _ _, hu, fun E hE _ => ?_, ⟨⟨L.pow.int_defined _ _ (mul_ne_zero hW
      (inv_ne_zero hu)), ⟨k₂, k₃⟩, k₄⟩, L.pow.int_defined _ _ hy0, zpow_ne_zero _ hy0⟩, _,
    hder, mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hu)), ?_⟩
  · simp only [hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "c" (by decide)
      (by decide), hE "d" (by decide) (by decide), hE "g" (by decide) (by decide), hE "m"
      (by decide) (by decide), hm, i1, L.pow.pow_int, and_true]
    exact ⟨L.pow.int_defined _ _ h0, hb, L.pow.int_defined _ _ hg⟩
  · generalize P.pow ((env "A") + (env "B") * I.ln ((env "e") * P.pow (((env "a") +
      (env "b") * v) * ((env "c") + (env "d") * v)⁻¹) (env "n"))) (env "p") = T
    rw [hf]
    generalize ((env "b") * (env "c") + -((env "a") * (env "d"))) = D' at h0 ⊢
    generalize ((env "c") + (env "d") * v) = U' at hu ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hu, zpow_ofNat]
    field_simp

theorem rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real : rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .real := rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex : rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.x rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.body rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.result rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.integrals
        rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have hm := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hd := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 10) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0 hm hq hd
  obtain ⟨k, hm⟩ := hm
  have i1 : (k : 𝕂) + 1 = ((k + 1 : ℤ) : 𝕂) := by push_cast; rfl
  have i2 : (k : 𝕂) + 2 = ((k + 2 : ℤ) : 𝕂) := by push_cast; rfl
  refine ⟨fun _ => ((env "b") * (env "c") + -((env "a") * (env "d"))) ^ (k + 1) * ((env "g") *
      ((env "d"))⁻¹) ^ k, fun v => ((env "a") + (env "b") * v) * ((env "c") + (env "d") * v)⁻¹,
      fun v hF => ?_⟩
  simp only [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  rw [hm] at hF ⊢
  obtain ⟨k₁, ⟨⟨hu, k₂⟩, k₃⟩, k₄⟩ := hF
  have hf : (env "f") + (env "g") * v = (env "g") * ((env "d"))⁻¹ * ((env "c") + (env "d") * v) :=
      by field_simp; linear_combination hq
  have hg := left_ne_zero_of_mul (hf ▸ L.pow.ne_zero _ _ k₁)
  have hy : (env "b") + -((env "d") * (((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹)) = ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ := by field_simp; ring
  have hy0 : ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hu)
  have hder : HasStrictDerivAt (fun v => ((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹) (((env "b") * (env "c") + -((env "a") * (env "d"))) * (((env "c") +
      (env "d") * v) ^ 2)⁻¹) v := by
    refine ((hasStrictDerivAt_affine _ _ v).fun_mul
      (show HasStrictDerivAt (fun v => ((env "c") + (env "d") * v)⁻¹) (-(((env "c") +
          (env "d") * v) ^ 2)⁻¹ * (env "d")) v from
        (hasStrictDerivAt_inv hu).comp v (hasStrictDerivAt_affine _ _ v))).congr_deriv ?_
    field_simp; ring
  rw [hy]
  simp only [i2, L.pow.pow_int]
  refine ⟨hasDerivAt_const _ _, hu, fun E hE _ => ?_, ⟨⟨⟨k₂, k₃⟩, k₄⟩, L.pow.int_defined _ _ hy0,
      zpow_ne_zero _ hy0⟩, _,
    hder, mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hu)), ?_⟩
  · simp only [hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "c" (by decide)
      (by decide), hE "d" (by decide) (by decide), hE "g" (by decide) (by decide), hE "m"
      (by decide) (by decide), hm, i1, L.pow.pow_int, and_true]
    exact ⟨L.pow.int_defined _ _ h0, hd, L.pow.int_defined _ _ hg⟩
  · generalize P.pow ((env "A") + (env "B") * I.ln ((env "e") * P.pow (((env "a") +
      (env "b") * v) * ((env "c") + (env "d") * v)⁻¹) (env "n"))) (env "p") = T
    rw [hf]
    generalize ((env "b") * (env "c") + -((env "a") * (env "d"))) = D' at h0 ⊢
    generalize ((env "c") + (env "d") * v) = U' at hu ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hu, zpow_ofNat]
    field_simp

theorem rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real : rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .real := rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex : rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
