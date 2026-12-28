module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules055To094OfPowerTimesPowersOfSinOrCosOfBinomial
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule055XPowerTimesPowerOfSinOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule056XPowerTimesPowerOfCosOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule057XPowerTimesPowerOfSinOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule058XPowerTimesPowerOfCosOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules059To070OfXPowerBySubstitution -- shake: keep (proof discovery)
import OSR.Toolkit.SubstitutionValues

@[expose] public section

/-! # Rubi section 4.1.12: substitutions that need no branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.result rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.integrals rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, variableExpression, integerExpression] at hc h0 ⊢
  slope_values [rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, ⟨N, rfl⟩, -, ⟨M, rfl⟩, -⟩ := hc
  refine ⟨-1, .of_forall fun x hF => ?_⟩
  obtain ⟨hm, hn, hp⟩ := hF
  have x0 := L.pow.ne_zero _ _ hm
  have i0 := inv_ne_zero x0
  rw [one_mul, show -1 * (N : 𝕜) = ((-N : ℤ) : 𝕜) by push_cast; ring, show (M : 𝕜) + 2 = ((M + 2 : ℤ) : 𝕜) by push_cast; ring]
  have eP : P.pow x⁻¹ ((-N : ℤ) : 𝕜) = P.pow x (N : 𝕜) := by
    rw [L.pow.pow_int, L.pow.pow_int, inv_zpow, zpow_neg, inv_inv]
  rw [eP]
  have d2 := L.pow.int_defined _ (M + 2) i0
  refine ⟨x0, ⟨⟨L.pow.int_defined _ _ i0, hp⟩, d2, L.alg.ne_zero _ _ d2⟩, rfl, ?_, mul_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (zpow_ne_zero _ x0))⟩
  generalize P.pow (a + b * I.sin (c + d * P.pow x (N : 𝕜))) p = Q
  rw [L.pow.pow_int, L.pow.pow_int, inv_zpow, inv_inv, zpow_add₀ x0, zpow_neg, zpow_ofNat]
  field_simp

theorem rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

theorem rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.result rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.integrals rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, variableExpression, integerExpression] at hc h0 ⊢
  slope_values [rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, ⟨N, rfl⟩, -, ⟨M, rfl⟩, -⟩ := hc
  refine ⟨-1, .of_forall fun x hF => ?_⟩
  obtain ⟨hm, hn, hp⟩ := hF
  have x0 := L.pow.ne_zero _ _ hm
  have i0 := inv_ne_zero x0
  rw [one_mul, show -1 * (N : 𝕜) = ((-N : ℤ) : 𝕜) by push_cast; ring, show (M : 𝕜) + 2 = ((M + 2 : ℤ) : 𝕜) by push_cast; ring]
  have eP : P.pow x⁻¹ ((-N : ℤ) : 𝕜) = P.pow x (N : 𝕜) := by
    rw [L.pow.pow_int, L.pow.pow_int, inv_zpow, zpow_neg, inv_inv]
  rw [eP]
  have d2 := L.pow.int_defined _ (M + 2) i0
  refine ⟨x0, ⟨⟨L.pow.int_defined _ _ i0, hp⟩, d2, L.alg.ne_zero _ _ d2⟩, rfl, ?_, mul_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (zpow_ne_zero _ x0))⟩
  generalize P.pow (a + b * I.cos (c + d * P.pow x (N : 𝕜))) p = Q
  rw [L.pow.pow_int, L.pow.pow_int, inv_zpow, inv_inv, zpow_add₀ x0, zpow_neg, zpow_ofNat]
  field_simp

theorem rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
