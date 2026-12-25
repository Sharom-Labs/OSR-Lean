module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Export
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.Heads.ImaginaryUnit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.C4.S4_1_12.Proofs3
public import OSR.Rubi.C4.S4_1_12.Stated
public import OSR.Rule
public import OSR.Toolkit.HalfAngleSubstitution
public import OSR.Toolkit.IntegerPowerShift
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionPowers
public import OSR.Toolkit.SubstitutionValues
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.12: substitutions that need no branch cut -/

namespace OSR.Rubi.S4_1_12

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule59_source_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule59_source.conditions rule59_source.body rule59_source.result rule59_source.integrals rule59_source.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rule59_source, Statements.Helpers.integrationBounds_add, Statements.Helpers.integrationBounds_mul, Statements.Helpers.integrationBounds_pow, Statements.Helpers.integrationBounds_v, Statements.Helpers.integrationBounds_z] at hc h0 ⊢
  slope_values [rule59_source] at hc h0 ⊢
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

theorem rule59_source_fractional_complex : CRule.HoldsF rule59_source .complex := rule59_source_substF Laws.complex openMaps_complex

theorem rule60_source_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule60_source.conditions rule60_source.body rule60_source.result rule60_source.integrals rule60_source.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rule60_source, Statements.Helpers.integrationBounds_add, Statements.Helpers.integrationBounds_mul, Statements.Helpers.integrationBounds_pow, Statements.Helpers.integrationBounds_v, Statements.Helpers.integrationBounds_z] at hc h0 ⊢
  slope_values [rule60_source] at hc h0 ⊢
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

theorem rule60_source_fractional_complex : CRule.HoldsF rule60_source .complex := rule60_source_substF Laws.complex openMaps_complex

end OSR.Rubi.S4_1_12
