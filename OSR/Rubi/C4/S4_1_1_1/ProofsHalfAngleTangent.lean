module

public import OSR.HeadSemantics
public import OSR.Rubi.C4.S4_1_1_1.StatedHalfAngleTangent
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.HalfAngleSubstitution
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionValues
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.1.1: the substitution tan((c + d x)/2) -/

namespace OSR.Rubi.S4_1_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule29_nonzero_cosine_isolated {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule29_nonzero_cosine.conditions rule29_nonzero_cosine.body rule29_nonzero_cosine.excluded := by
  intro env hcs t _ e he
  have hc := L.conds_of hcs
  slope_values [rule29_nonzero_cosine] at hc
  obtain rfl := List.mem_singleton.1 he
  have d0 : env "d" * 2⁻¹ ≠ 0 := mul_ne_zero (by tauto) (by norm_num)
  refine (L.fn.cos_isolated (env "c" * 2⁻¹) d0 t).mono fun v hv => ?_
  have e : (env "c" + env "d" * v) * 2⁻¹ = env "c" * 2⁻¹ + env "d" * 2⁻¹ * v := by ring
  constructor
  · simp [DefinedF, evalF]
  · have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    simpa [evalF, zpow_neg, zpow_ofNat, h2, h4, e] using hv

theorem rule29_nonzero_cosine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) (H : HalfAngle I) :
    AntiderivSubstHoldsF I P "x" rule29_nonzero_cosine.conditions (away rule29_nonzero_cosine.body rule29_nonzero_cosine.excluded) rule29_nonzero_cosine.result rule29_nonzero_cosine.integrals rule29_nonzero_cosine.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rule29_nonzero_cosine, away] at hc h0 ⊢
  slope_values [rule29_nonzero_cosine] at hc h0 ⊢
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
  refine ⟨⟨⟨hT, hd, φ0⟩, FnDeriv.tan L.fn hT rfl⟩, ⟨hd, mul_ne_zero hB D0⟩, ⟨hd, d0⟩, rfl, ?_, ?_⟩
  · clear e1 e2 us uc hT D0 N0 q h0 h2 h4
    generalize I.cos ((c + d * x) * 2⁻¹) = k at *
    generalize a + b * I.sin (c + I.pi * 2⁻¹ + d * x) = W at *
    field_simp
  · exact mul_ne_zero (mul_ne_zero ((inv_ne_zero N0)) (mul_ne_zero d0 (inv_ne_zero two_ne_zero))) (inv_ne_zero φ0)

theorem rule29_nonzero_cosine_v2fractional_real : CRule.HoldsFX rule29_nonzero_cosine.heads rule29_nonzero_cosine .real :=
  ⟨by simp [Supported, rule29_nonzero_cosine.heads], fun E _ => ⟨rule29_nonzero_cosine_isolated (Laws.realWith E), rule29_nonzero_cosine_substF (Laws.realWith E) openMaps_real halfAngle_real⟩⟩

theorem rule29_nonzero_cosine_v2fractional_complex : CRule.HoldsFX rule29_nonzero_cosine.heads rule29_nonzero_cosine .complex :=
  ⟨by simp [Supported, rule29_nonzero_cosine.heads], fun E _ => ⟨rule29_nonzero_cosine_isolated (Laws.complexWith E), rule29_nonzero_cosine_substF (Laws.complexWith E) openMaps_complex halfAngle_complex⟩⟩

theorem rule30_nonzero_cosine_isolated {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule30_nonzero_cosine.conditions rule30_nonzero_cosine.body rule30_nonzero_cosine.excluded := by
  intro env hcs t _ e he
  have hc := L.conds_of hcs
  slope_values [rule30_nonzero_cosine] at hc
  obtain rfl := List.mem_singleton.1 he
  have d0 : env "d" * 2⁻¹ ≠ 0 := mul_ne_zero (by tauto) (by norm_num)
  refine (L.fn.cos_isolated (env "c" * 2⁻¹) d0 t).mono fun v hv => ?_
  have e : (env "c" + env "d" * v) * 2⁻¹ = env "c" * 2⁻¹ + env "d" * 2⁻¹ * v := by ring
  constructor
  · simp [DefinedF, evalF]
  · have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    simpa [evalF, zpow_neg, zpow_ofNat, h2, h4, e] using hv

theorem rule30_nonzero_cosine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) (H : HalfAngle I) :
    AntiderivSubstHoldsF I P "x" rule30_nonzero_cosine.conditions (away rule30_nonzero_cosine.body rule30_nonzero_cosine.excluded) rule30_nonzero_cosine.result rule30_nonzero_cosine.integrals rule30_nonzero_cosine.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rule30_nonzero_cosine, away] at hc h0 ⊢
  slope_values [rule30_nonzero_cosine] at hc h0 ⊢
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
  refine ⟨⟨⟨hT, hd, φ0⟩, FnDeriv.tan L.fn hT rfl⟩, ⟨⟨hd, hd⟩, mul_ne_zero hB D0⟩, ⟨hd, d0⟩, rfl, ?_, ?_⟩
  · clear e1 e2 us uc hT D0 N0 q h0 h2 h4
    generalize I.cos ((c + d * x) * 2⁻¹) = k at *
    generalize a + b * I.sin (c + d * x) = W at *
    field_simp
  · exact mul_ne_zero (mul_ne_zero ((inv_ne_zero N0)) (mul_ne_zero d0 (inv_ne_zero two_ne_zero))) (inv_ne_zero φ0)

theorem rule30_nonzero_cosine_v2fractional_real : CRule.HoldsFX rule30_nonzero_cosine.heads rule30_nonzero_cosine .real :=
  ⟨by simp [Supported, rule30_nonzero_cosine.heads], fun E _ => ⟨rule30_nonzero_cosine_isolated (Laws.realWith E), rule30_nonzero_cosine_substF (Laws.realWith E) openMaps_real halfAngle_real⟩⟩

theorem rule30_nonzero_cosine_v2fractional_complex : CRule.HoldsFX rule30_nonzero_cosine.heads rule30_nonzero_cosine .complex :=
  ⟨by simp [Supported, rule30_nonzero_cosine.heads], fun E _ => ⟨rule30_nonzero_cosine_isolated (Laws.complexWith E), rule30_nonzero_cosine_substF (Laws.complexWith E) openMaps_complex halfAngle_complex⟩⟩

end OSR.Rubi.S4_1_1_1
