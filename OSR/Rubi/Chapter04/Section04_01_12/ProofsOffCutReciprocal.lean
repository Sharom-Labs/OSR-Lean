module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedOffCutReciprocal
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.1.12: the substitution 1/x, off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts.conditions rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts.body F' [((.pow (.var "x") (.int (-1))), (.var "m"))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts.result rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts.integrals rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨N, rfl⟩ := hc
  obtain ⟨h1, hx, hp⟩ := hF
  have E0 := L.pow.ne_zero _ _ h1
  have e0 := left_ne_zero_of_mul E0
  have x0 := right_ne_zero_of_mul E0
  have i0 := inv_ne_zero x0
  rw [one_mul, show -1 * (N : 𝕜) = ((-N : ℤ) : 𝕜) by push_cast; ring, show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring]
  have eP : P.pow x⁻¹ ((-N : ℤ) : 𝕜) = P.pow x (N : 𝕜) := by
    rw [L.pow.pow_int, L.pow.pow_int, inv_zpow, zpow_neg, inv_inv]
  have d2 := L.pow.shift_defined _ _ 2 hz
  have t0 : 1 * (-1 * x ^ (-2 : ℤ)) ≠ 0 := mul_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (zpow_ne_zero _ x0))
  rw [eP]
  refine ⟨x0, ⟨⟨L.pow.int_defined _ _ i0, hp⟩, d2, L.alg.ne_zero _ _ d2⟩, ⟨⟨by norm_num, ⟨e0, x0⟩, h1⟩, x0, hz⟩, by ring, ?_, .inr (.inl t0)⟩
  rw [L.pow.pow_add_int _ _ _ i0]
  have p1 := L.alg.ne_zero _ _ hz
  generalize P.pow (a + b * I.sin (c + d * P.pow x (N : 𝕜))) p = Q
  rw [inv_zpow, zpow_neg, zpow_ofNat]
  generalize P.pow x⁻¹ m = Y at *
  generalize P.pow (e * x) m = Z at *
  field_simp

theorem rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts.conditions rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts.body rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have h0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v hv => by
    slope_values [rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts] at hv
    exact right_ne_zero_of_mul (L.pow.ne_zero _ _ hv.1)
  exact ⟨h0.mono fun v hv => by slope_values [rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts]; try exact hv,
    ((HasNonzeroDerivativeNear.inv (HasNonzeroDerivativeNear.var t) h0)).congr fun v => by slope_values [rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts]⟩

theorem rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts.heads rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts.heads]) rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAwayFromBranchCuts]))

theorem rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts.conditions rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts.body F' [((.pow (.var "x") (.int (-1))), (.var "m"))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts.result rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts.integrals rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨N, rfl⟩ := hc
  obtain ⟨h1, hx, hp⟩ := hF
  have E0 := L.pow.ne_zero _ _ h1
  have e0 := left_ne_zero_of_mul E0
  have x0 := right_ne_zero_of_mul E0
  have i0 := inv_ne_zero x0
  rw [one_mul, show -1 * (N : 𝕜) = ((-N : ℤ) : 𝕜) by push_cast; ring, show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring]
  have eP : P.pow x⁻¹ ((-N : ℤ) : 𝕜) = P.pow x (N : 𝕜) := by
    rw [L.pow.pow_int, L.pow.pow_int, inv_zpow, zpow_neg, inv_inv]
  have d2 := L.pow.shift_defined _ _ 2 hz
  have t0 : 1 * (-1 * x ^ (-2 : ℤ)) ≠ 0 := mul_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (zpow_ne_zero _ x0))
  rw [eP]
  refine ⟨x0, ⟨⟨L.pow.int_defined _ _ i0, hp⟩, d2, L.alg.ne_zero _ _ d2⟩, ⟨⟨by norm_num, ⟨e0, x0⟩, h1⟩, x0, hz⟩, by ring, ?_, .inr (.inl t0)⟩
  rw [L.pow.pow_add_int _ _ _ i0]
  have p1 := L.alg.ne_zero _ _ hz
  generalize P.pow (a + b * I.cos (c + d * P.pow x (N : 𝕜))) p = Q
  rw [inv_zpow, zpow_neg, zpow_ofNat]
  generalize P.pow x⁻¹ m = Y at *
  generalize P.pow (e * x) m = Z at *
  field_simp

theorem rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts.conditions rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts.body rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have h0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v hv => by
    slope_values [rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts] at hv
    exact right_ne_zero_of_mul (L.pow.ne_zero _ _ hv.1)
  exact ⟨h0.mono fun v hv => by slope_values [rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts]; try exact hv,
    ((HasNonzeroDerivativeNear.inv (HasNonzeroDerivativeNear.var t) h0)).congr fun v => by slope_values [rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts]⟩

theorem rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts.heads rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts.heads]) rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAwayFromBranchCuts]))

end OSR.Rubi
