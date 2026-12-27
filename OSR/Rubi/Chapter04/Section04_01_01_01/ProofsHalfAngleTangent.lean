module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedHalfAngleTangent
public import OSR.Toolkit.HalfAngleSubstitution
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.1.1: the substitution tan((c + d x)/2) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero.conditions rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero.body rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero.excluded := by
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero] at hc
  obtain rfl := List.mem_singleton.1 he
  have d0 : env "d" * 2⁻¹ ≠ 0 := mul_ne_zero (by tauto) (by norm_num)
  refine (L.fn.eventually_cos_linear_ne_zero (env "c" * 2⁻¹) d0 t).mono fun v hv => ?_
  have e : (env "c" + env "d" * v) * 2⁻¹ = env "c" * 2⁻¹ + env "d" * 2⁻¹ * v := by ring
  constructor
  · simp [DefinedWithPowers, evalWithPowers]
  · have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    simpa [evalWithPowers, zpow_neg, zpow_ofNat, h2, h4, e] using hv

theorem rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (H : HalfAngleLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero.conditions (undefinedAtZerosOf rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero.body rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero.excluded) rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero.result rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero.integrals rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero, undefinedAtZerosOf] at hc h0 ⊢
  slope_values [rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
  have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
  simp only [h2, h4, zero_div, add_zero] at h0 ⊢
  obtain ⟨⟨hd, φ0⟩, d0⟩ := hc
  refine ⟨2 * I.ext.fn "e" [c, d] * d⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨hB, -, hC⟩ := hF
  have q := L.fn.sq ((c + d * x) * 2⁻¹)
  have us := H.sin (c + d * x)
  have uc := H.cos (c + d * x)
  have hT := L.fn.tan_of _ hC
  have e1 : 1 + I.tan ((c + d * x) * 2⁻¹) ^ 2 = (I.cos ((c + d * x) * 2⁻¹) ^ 2)⁻¹ := by
    rw [L.fn.tan_eq]
    generalize I.sin ((c + d * x) * 2⁻¹) = s at *
    generalize I.cos ((c + d * x) * 2⁻¹) = k at *
    linear_combination (norm := (field_simp; ring)) (1 / k ^ 2) * q
  have e2 : a + b + (a + -1 * b) * I.ext.fn "e" [c, d] ^ 2 * (I.tan ((c + d * x) * 2⁻¹) * (I.ext.fn "e" [c, d])⁻¹) ^ 2 = (a + b * I.sin (c + I.pi * 2⁻¹ + d * x)) * (I.cos ((c + d * x) * 2⁻¹) ^ 2)⁻¹ := by
    rw [show c + I.pi * 2⁻¹ + d * x = c + d * x + I.pi * 2⁻¹ by ring, H.shift]
    rw [L.fn.tan_eq, uc]
    generalize I.sin ((c + d * x) * 2⁻¹) = s at *
    generalize I.cos ((c + d * x) * 2⁻¹) = k at *
    linear_combination (norm := (field_simp; ring)) (a / k ^ 2) * q
  have N0 : I.cos ((c + d * x) * 2⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 hC
  have D0 : (I.cos ((c + d * x) * 2⁻¹) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (by exact N0)
  rw [e1, e2]
  refine ⟨⟨⟨hT, hd, φ0⟩, FunctionHasDerivativeAt.tan L.fn hT rfl⟩, ⟨hd, mul_ne_zero hB D0⟩, ⟨hd, d0⟩, rfl, ?_, ?_⟩
  · clear e1 e2 us uc hT D0 N0 q h0 h2 h4
    generalize I.cos ((c + d * x) * 2⁻¹) = k at *
    generalize a + b * I.sin (c + I.pi * 2⁻¹ + d * x) = W at *
    field_simp
  · exact mul_ne_zero (mul_ne_zero ((inv_ne_zero N0)) (mul_ne_zero d0 (inv_ne_zero two_ne_zero))) (inv_ne_zero φ0)

theorem rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero.heads rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero.heads], fun E _ => ⟨rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real halfAngleLaws_real⟩⟩

theorem rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero.heads rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero.heads], fun E _ => ⟨rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex halfAngleLaws_complex⟩⟩

theorem rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero.conditions rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero.body rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero.excluded := by
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero] at hc
  obtain rfl := List.mem_singleton.1 he
  have d0 : env "d" * 2⁻¹ ≠ 0 := mul_ne_zero (by tauto) (by norm_num)
  refine (L.fn.eventually_cos_linear_ne_zero (env "c" * 2⁻¹) d0 t).mono fun v hv => ?_
  have e : (env "c" + env "d" * v) * 2⁻¹ = env "c" * 2⁻¹ + env "d" * 2⁻¹ * v := by ring
  constructor
  · simp [DefinedWithPowers, evalWithPowers]
  · have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    simpa [evalWithPowers, zpow_neg, zpow_ofNat, h2, h4, e] using hv

theorem rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (H : HalfAngleLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero.conditions (undefinedAtZerosOf rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero.body rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero.excluded) rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero.result rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero.integrals rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero, undefinedAtZerosOf] at hc h0 ⊢
  slope_values [rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
  have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
  simp only [h2, h4, zero_div, add_zero] at h0 ⊢
  obtain ⟨⟨hd, φ0⟩, d0⟩ := hc
  refine ⟨2 * I.ext.fn "e" [c, d] * d⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨hB, -, hC⟩ := hF
  have q := L.fn.sq ((c + d * x) * 2⁻¹)
  have us := H.sin (c + d * x)
  have uc := H.cos (c + d * x)
  have hT := L.fn.tan_of _ hC
  have e1 : 1 + I.tan ((c + d * x) * 2⁻¹) ^ 2 = (I.cos ((c + d * x) * 2⁻¹) ^ 2)⁻¹ := by
    rw [L.fn.tan_eq]
    generalize I.sin ((c + d * x) * 2⁻¹) = s at *
    generalize I.cos ((c + d * x) * 2⁻¹) = k at *
    linear_combination (norm := (field_simp; ring)) (1 / k ^ 2) * q
  have e2 : a + 2 * b * I.ext.fn "e" [c, d] * (I.tan ((c + d * x) * 2⁻¹) * (I.ext.fn "e" [c, d])⁻¹) + a * I.ext.fn "e" [c, d] ^ 2 * (I.tan ((c + d * x) * 2⁻¹) * (I.ext.fn "e" [c, d])⁻¹) ^ 2 = (a + b * I.sin (c + d * x)) * (I.cos ((c + d * x) * 2⁻¹) ^ 2)⁻¹ := by
    rw [L.fn.tan_eq, us]
    generalize I.sin ((c + d * x) * 2⁻¹) = s at *
    generalize I.cos ((c + d * x) * 2⁻¹) = k at *
    linear_combination (norm := (field_simp; ring)) (a / k ^ 2) * q
  have N0 : I.cos ((c + d * x) * 2⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 hC
  have D0 : (I.cos ((c + d * x) * 2⁻¹) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (by exact N0)
  rw [e1, e2]
  refine ⟨⟨⟨hT, hd, φ0⟩, FunctionHasDerivativeAt.tan L.fn hT rfl⟩, ⟨⟨hd, hd⟩, mul_ne_zero hB D0⟩, ⟨hd, d0⟩, rfl, ?_, ?_⟩
  · clear e1 e2 us uc hT D0 N0 q h0 h2 h4
    generalize I.cos ((c + d * x) * 2⁻¹) = k at *
    generalize a + b * I.sin (c + d * x) = W at *
    field_simp
  · exact mul_ne_zero (mul_ne_zero ((inv_ne_zero N0)) (mul_ne_zero d0 (inv_ne_zero two_ne_zero))) (inv_ne_zero φ0)

theorem rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero.heads rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero.heads], fun E _ => ⟨rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real halfAngleLaws_real⟩⟩

theorem rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero.heads rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero.heads], fun E _ => ⟨rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex halfAngleLaws_complex⟩⟩

end OSR.Rubi
