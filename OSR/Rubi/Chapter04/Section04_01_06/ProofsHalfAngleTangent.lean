module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedHalfAngleTangent
public import OSR.Toolkit.HalfAngleSubstitution
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.6: substitutions with the tangent or the cotangent of a half angle -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.conditions rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.body rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.excluded := by
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero] at hc
  obtain rfl := List.mem_singleton.1 he
  have d0 : env "e" * 2⁻¹ ≠ 0 := mul_ne_zero (by tauto) (by norm_num)
  refine (L.fn.eventually_sin_linear_ne_zero (env "d" * 2⁻¹) d0 t).mono fun v hv => ?_
  have e : (env "d" + env "e" * v) * 2⁻¹ = env "d" * 2⁻¹ + env "e" * 2⁻¹ * v := by ring
  constructor
  · simp [DefinedWithPowers, evalWithPowers]
  · have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    simpa [evalWithPowers, zpow_neg, zpow_ofNat, h2, h4, e] using hv

theorem rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (H : HalfAngleLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.conditions (undefinedAtZerosOf rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.body rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.excluded) rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.result rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.integrals rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero, undefinedAtZerosOf] at hc h0 ⊢
  slope_values [rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
  have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
  simp only [h2, h4, zero_div, add_zero] at h0 ⊢
  obtain ⟨h1, ⟨hd, φ0⟩, d0⟩ := hc
  refine ⟨-1 * I.ext.fn "f" [d, e] * e⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨hB, -, hC⟩ := hF
  have q := L.fn.sq ((d + e * x) * 2⁻¹)
  have us := H.sin (d + e * x)
  have uc := H.cos (d + e * x)
  have hT := L.fn.cot_of _ hC
  have e1 : 1 + I.fn .cot ((d + e * x) * 2⁻¹) ^ 2 = (I.sin ((d + e * x) * 2⁻¹) ^ 2)⁻¹ := by
    rw [L.fn.cot_eq]
    generalize I.sin ((d + e * x) * 2⁻¹) = s at *
    generalize I.cos ((d + e * x) * 2⁻¹) = k at *
    linear_combination (norm := (field_simp; ring)) (1 / s ^ 2) * q
  have e2 : a + c * I.ext.fn "f" [d, e] * (I.fn .cot ((d + e * x) * 2⁻¹) * (I.ext.fn "f" [d, e])⁻¹) = (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) * (2 * I.sin ((d + e * x) * 2⁻¹) ^ 2)⁻¹ := by
    rw [L.fn.cot_eq, us, uc]
    generalize I.sin ((d + e * x) * 2⁻¹) = s at *
    generalize I.cos ((d + e * x) * 2⁻¹) = k at *
    linear_combination (norm := (field_simp; ring)) (a / (2 * s ^ 2)) * q - ((k ^ 2 - s ^ 2) / (2 * s ^ 2)) * h1
  have N0 : I.sin ((d + e * x) * 2⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 hC
  have D0 : (2 * I.sin ((d + e * x) * 2⁻¹) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (by exact mul_ne_zero two_ne_zero N0)
  rw [e1, e2]
  refine ⟨⟨⟨hT, hd, φ0⟩, FunctionHasDerivativeAt.cot L.fn hT rfl⟩, ⟨hd, mul_ne_zero hB D0⟩, ⟨hd, d0⟩, rfl, ?_, ?_⟩
  · clear e1 e2 us uc hT D0 N0 q h0 h2 h4
    generalize I.sin ((d + e * x) * 2⁻¹) = k at *
    generalize a + b * I.cos (d + e * x) + c * I.sin (d + e * x) = W at *
    field_simp
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero N0)) (mul_ne_zero d0 (inv_ne_zero two_ne_zero))) (inv_ne_zero φ0)

theorem rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.heads rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.heads], fun E _ => ⟨rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real halfAngleLaws_real⟩⟩

theorem rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.heads rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.heads], fun E _ => ⟨rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_06Rule012OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex halfAngleLaws_complex⟩⟩

theorem rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.conditions rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.body rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.excluded := by
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero] at hc
  obtain rfl := List.mem_singleton.1 he
  have d0 : env "e" * 2⁻¹ ≠ 0 := mul_ne_zero (by tauto) (by norm_num)
  refine (L.fn.eventually_cos_linear_ne_zero (env "d" * 2⁻¹ + I.pi * 4⁻¹) d0 t).mono fun v hv => ?_
  have e : (env "d" + env "e" * v) * 2⁻¹ + I.pi * 4⁻¹ = env "d" * 2⁻¹ + I.pi * 4⁻¹ + env "e" * 2⁻¹ * v := by ring
  constructor
  · simp [DefinedWithPowers, evalWithPowers]
  · have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    simpa [evalWithPowers, zpow_neg, zpow_ofNat, h2, h4, e] using hv

theorem rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (H : HalfAnglePlusQuarterPiLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.conditions (undefinedAtZerosOf rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.body rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.excluded) rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.result rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.integrals rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero, undefinedAtZerosOf] at hc h0 ⊢
  slope_values [rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
  have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
  simp only [h2, h4, zero_div, add_zero] at h0 ⊢
  obtain ⟨h1, ⟨hd, φ0⟩, d0⟩ := hc
  refine ⟨I.ext.fn "f" [d, e] * e⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨hB, -, hC⟩ := hF
  have q := L.fn.sq ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹)
  have us := H.sin (d + e * x)
  have uc := H.cos (d + e * x)
  have hT := L.fn.tan_of _ hC
  have e1 : 1 + I.tan ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) ^ 2 = (I.cos ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) ^ 2)⁻¹ := by
    rw [L.fn.tan_eq]
    generalize I.sin ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) = s at *
    generalize I.cos ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) = k at *
    linear_combination (norm := (field_simp; ring)) (1 / k ^ 2) * q
  have e2 : a + b * I.ext.fn "f" [d, e] * (I.tan ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) * (I.ext.fn "f" [d, e])⁻¹) = (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) * (2 * I.cos ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) ^ 2)⁻¹ := by
    rw [L.fn.tan_eq, us, uc]
    generalize I.sin ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) = s at *
    generalize I.cos ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) = k at *
    linear_combination (norm := (field_simp; ring)) (a / (2 * k ^ 2)) * q - ((s ^ 2 - k ^ 2) / (2 * k ^ 2)) * h1
  have N0 : I.cos ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 hC
  have D0 : (2 * I.cos ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (by exact mul_ne_zero two_ne_zero N0)
  rw [e1, e2]
  refine ⟨⟨⟨hT, hd, φ0⟩, FunctionHasDerivativeAt.tan L.fn hT rfl⟩, ⟨hd, mul_ne_zero hB D0⟩, ⟨hd, d0⟩, rfl, ?_, ?_⟩
  · clear e1 e2 us uc hT D0 N0 q h0 h2 h4
    generalize I.cos ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) = k at *
    generalize a + b * I.cos (d + e * x) + c * I.sin (d + e * x) = W at *
    field_simp
  · exact mul_ne_zero (mul_ne_zero ((inv_ne_zero N0)) (mul_ne_zero d0 (inv_ne_zero two_ne_zero))) (inv_ne_zero φ0)

theorem rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.heads rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.heads], fun E _ => ⟨rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real halfAnglePlusQuarterPiLaws_real⟩⟩

theorem rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.heads rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.heads], fun E _ => ⟨rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_06Rule013OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex halfAnglePlusQuarterPiLaws_complex⟩⟩

theorem rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.conditions rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.body rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.excluded := by
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero] at hc
  obtain rfl := List.mem_singleton.1 he
  have d0 : env "e" * 2⁻¹ ≠ 0 := mul_ne_zero (by tauto) (by norm_num)
  refine (L.fn.eventually_sin_linear_ne_zero (env "d" * 2⁻¹ + I.pi * 4⁻¹) d0 t).mono fun v hv => ?_
  have e : (env "d" + env "e" * v) * 2⁻¹ + I.pi * 4⁻¹ = env "d" * 2⁻¹ + I.pi * 4⁻¹ + env "e" * 2⁻¹ * v := by ring
  constructor
  · simp [DefinedWithPowers, evalWithPowers]
  · have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    simpa [evalWithPowers, zpow_neg, zpow_ofNat, h2, h4, e] using hv

theorem rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (H : HalfAnglePlusQuarterPiLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.conditions (undefinedAtZerosOf rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.body rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.excluded) rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.result rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.integrals rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero, undefinedAtZerosOf] at hc h0 ⊢
  slope_values [rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
  have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
  simp only [h2, h4, zero_div, add_zero] at h0 ⊢
  obtain ⟨h1, ⟨hd, φ0⟩, d0⟩ := hc
  refine ⟨-1 * I.ext.fn "f" [d, e] * e⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨hB, -, hC⟩ := hF
  have q := L.fn.sq ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹)
  have us := H.sin (d + e * x)
  have uc := H.cos (d + e * x)
  have hT := L.fn.cot_of _ hC
  have e1 : 1 + I.fn .cot ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) ^ 2 = (I.sin ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) ^ 2)⁻¹ := by
    rw [L.fn.cot_eq]
    generalize I.sin ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) = s at *
    generalize I.cos ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) = k at *
    linear_combination (norm := (field_simp; ring)) (1 / s ^ 2) * q
  have e2 : a + b * I.ext.fn "f" [d, e] * (I.fn .cot ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) * (I.ext.fn "f" [d, e])⁻¹) = (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) * (2 * I.sin ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) ^ 2)⁻¹ := by
    rw [L.fn.cot_eq, us, uc]
    generalize I.sin ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) = s at *
    generalize I.cos ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) = k at *
    linear_combination (norm := (field_simp; ring)) (a / (2 * s ^ 2)) * q + ((s ^ 2 - k ^ 2) / (2 * s ^ 2)) * h1
  have N0 : I.sin ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 hC
  have D0 : (2 * I.sin ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (by exact mul_ne_zero two_ne_zero N0)
  rw [e1, e2]
  refine ⟨⟨⟨hT, hd, φ0⟩, FunctionHasDerivativeAt.cot L.fn hT rfl⟩, ⟨hd, mul_ne_zero hB D0⟩, ⟨hd, d0⟩, rfl, ?_, ?_⟩
  · clear e1 e2 us uc hT D0 N0 q h0 h2 h4
    generalize I.sin ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) = k at *
    generalize a + b * I.cos (d + e * x) + c * I.sin (d + e * x) = W at *
    field_simp
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero N0)) (mul_ne_zero d0 (inv_ne_zero two_ne_zero))) (inv_ne_zero φ0)

theorem rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.heads rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.heads], fun E _ => ⟨rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real halfAnglePlusQuarterPiLaws_real⟩⟩

theorem rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.heads rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero.heads], fun E _ => ⟨rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_06Rule014OneOverLinearInCosAndSinSubstitutionWhereSinNonzero_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex halfAnglePlusQuarterPiLaws_complex⟩⟩

theorem rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.conditions rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.body rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.excluded := by
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero] at hc
  obtain rfl := List.mem_singleton.1 he
  have d0 : env "e" * 2⁻¹ ≠ 0 := mul_ne_zero (by tauto) (by norm_num)
  refine (L.fn.eventually_cos_linear_ne_zero (env "d" * 2⁻¹) d0 t).mono fun v hv => ?_
  have e : (env "d" + env "e" * v) * 2⁻¹ = env "d" * 2⁻¹ + env "e" * 2⁻¹ * v := by ring
  constructor
  · simp [DefinedWithPowers, evalWithPowers]
  · have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    simpa [evalWithPowers, zpow_neg, zpow_ofNat, h2, h4, e] using hv

theorem rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (H : HalfAngleLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.conditions (undefinedAtZerosOf rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.body rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.excluded) rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.result rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.integrals rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero, undefinedAtZerosOf] at hc h0 ⊢
  slope_values [rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
  have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
  simp only [h2, h4, zero_div, add_zero] at h0 ⊢
  obtain ⟨⟨hd, φ0⟩, d0⟩ := hc
  refine ⟨2 * I.ext.fn "f" [d, e] * e⁻¹, .of_forall fun x hF => ?_⟩
  obtain ⟨hB, -, hC⟩ := hF
  have q := L.fn.sq ((d + e * x) * 2⁻¹)
  have us := H.sin (d + e * x)
  have uc := H.cos (d + e * x)
  have hT := L.fn.tan_of _ hC
  have e1 : 1 + I.tan ((d + e * x) * 2⁻¹) ^ 2 = (I.cos ((d + e * x) * 2⁻¹) ^ 2)⁻¹ := by
    rw [L.fn.tan_eq]
    generalize I.sin ((d + e * x) * 2⁻¹) = s at *
    generalize I.cos ((d + e * x) * 2⁻¹) = k at *
    linear_combination (norm := (field_simp; ring)) (1 / k ^ 2) * q
  have e2 : a + b + 2 * c * I.ext.fn "f" [d, e] * (I.tan ((d + e * x) * 2⁻¹) * (I.ext.fn "f" [d, e])⁻¹) + (a + -1 * b) * I.ext.fn "f" [d, e] ^ 2 * (I.tan ((d + e * x) * 2⁻¹) * (I.ext.fn "f" [d, e])⁻¹) ^ 2 = (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) * (I.cos ((d + e * x) * 2⁻¹) ^ 2)⁻¹ := by
    rw [L.fn.tan_eq, us, uc]
    generalize I.sin ((d + e * x) * 2⁻¹) = s at *
    generalize I.cos ((d + e * x) * 2⁻¹) = k at *
    linear_combination (norm := (field_simp; ring)) (a / k ^ 2) * q
  have N0 : I.cos ((d + e * x) * 2⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 hC
  have D0 : (I.cos ((d + e * x) * 2⁻¹) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (by exact N0)
  rw [e1, e2]
  refine ⟨⟨⟨hT, hd, φ0⟩, FunctionHasDerivativeAt.tan L.fn hT rfl⟩, ⟨⟨hd, hd⟩, mul_ne_zero hB D0⟩, ⟨hd, d0⟩, rfl, ?_, ?_⟩
  · clear e1 e2 us uc hT D0 N0 q h0 h2 h4
    generalize I.cos ((d + e * x) * 2⁻¹) = k at *
    generalize a + b * I.cos (d + e * x) + c * I.sin (d + e * x) = W at *
    field_simp
  · exact mul_ne_zero (mul_ne_zero ((inv_ne_zero N0)) (mul_ne_zero d0 (inv_ne_zero two_ne_zero))) (inv_ne_zero φ0)

theorem rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.heads rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.heads], fun E _ => ⟨rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real halfAngleLaws_real⟩⟩

theorem rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.heads rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero.heads], fun E _ => ⟨rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_06Rule015OneOverLinearInCosAndSinSubstitutionWhereCosNonzero_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex halfAngleLaws_complex⟩⟩

end OSR.Rubi
