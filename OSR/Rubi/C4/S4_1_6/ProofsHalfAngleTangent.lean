module

public import OSR.HeadSemantics
public import OSR.Rubi.C4.S4_1_6.StatedHalfAngleTangent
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

/-! # Rubi section 4.1.6: substitutions with the tangent or the cotangent of a half angle -/

namespace OSR.Rubi.S4_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule12_nonzero_sine_isolated {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule12_nonzero_sine.conditions rule12_nonzero_sine.body rule12_nonzero_sine.excluded := by
  intro env hcs t _ e he
  have hc := L.conds_of hcs
  slope_values [rule12_nonzero_sine] at hc
  obtain rfl := List.mem_singleton.1 he
  have d0 : env "e" * 2⁻¹ ≠ 0 := mul_ne_zero (by tauto) (by norm_num)
  refine (L.fn.sin_isolated (env "d" * 2⁻¹) d0 t).mono fun v hv => ?_
  have e : (env "d" + env "e" * v) * 2⁻¹ = env "d" * 2⁻¹ + env "e" * 2⁻¹ * v := by ring
  constructor
  · simp [DefinedF, evalF]
  · have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    simpa [evalF, zpow_neg, zpow_ofNat, h2, h4, e] using hv

theorem rule12_nonzero_sine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) (H : HalfAngle I) :
    AntiderivSubstHoldsF I P "x" rule12_nonzero_sine.conditions (away rule12_nonzero_sine.body rule12_nonzero_sine.excluded) rule12_nonzero_sine.result rule12_nonzero_sine.integrals rule12_nonzero_sine.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rule12_nonzero_sine, away] at hc h0 ⊢
  slope_values [rule12_nonzero_sine] at hc h0 ⊢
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
  refine ⟨⟨⟨hT, hd, φ0⟩, FnDeriv.cot L.fn hT rfl⟩, ⟨hd, mul_ne_zero hB D0⟩, ⟨hd, d0⟩, rfl, ?_, ?_⟩
  · clear e1 e2 us uc hT D0 N0 q h0 h2 h4
    generalize I.sin ((d + e * x) * 2⁻¹) = k at *
    generalize a + b * I.cos (d + e * x) + c * I.sin (d + e * x) = W at *
    field_simp
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero N0)) (mul_ne_zero d0 (inv_ne_zero two_ne_zero))) (inv_ne_zero φ0)

theorem rule12_nonzero_sine_v2fractional_real : CRule.HoldsFX rule12_nonzero_sine.heads rule12_nonzero_sine .real :=
  ⟨by simp [Supported, rule12_nonzero_sine.heads], fun E _ => ⟨rule12_nonzero_sine_isolated (Laws.realWith E), rule12_nonzero_sine_substF (Laws.realWith E) openMaps_real halfAngle_real⟩⟩

theorem rule12_nonzero_sine_v2fractional_complex : CRule.HoldsFX rule12_nonzero_sine.heads rule12_nonzero_sine .complex :=
  ⟨by simp [Supported, rule12_nonzero_sine.heads], fun E _ => ⟨rule12_nonzero_sine_isolated (Laws.complexWith E), rule12_nonzero_sine_substF (Laws.complexWith E) openMaps_complex halfAngle_complex⟩⟩

theorem rule13_nonzero_cosine_isolated {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule13_nonzero_cosine.conditions rule13_nonzero_cosine.body rule13_nonzero_cosine.excluded := by
  intro env hcs t _ e he
  have hc := L.conds_of hcs
  slope_values [rule13_nonzero_cosine] at hc
  obtain rfl := List.mem_singleton.1 he
  have d0 : env "e" * 2⁻¹ ≠ 0 := mul_ne_zero (by tauto) (by norm_num)
  refine (L.fn.cos_isolated (env "d" * 2⁻¹ + I.pi * 4⁻¹) d0 t).mono fun v hv => ?_
  have e : (env "d" + env "e" * v) * 2⁻¹ + I.pi * 4⁻¹ = env "d" * 2⁻¹ + I.pi * 4⁻¹ + env "e" * 2⁻¹ * v := by ring
  constructor
  · simp [DefinedF, evalF]
  · have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    simpa [evalF, zpow_neg, zpow_ofNat, h2, h4, e] using hv

theorem rule13_nonzero_cosine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) (H : QuarterAngle I) :
    AntiderivSubstHoldsF I P "x" rule13_nonzero_cosine.conditions (away rule13_nonzero_cosine.body rule13_nonzero_cosine.excluded) rule13_nonzero_cosine.result rule13_nonzero_cosine.integrals rule13_nonzero_cosine.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rule13_nonzero_cosine, away] at hc h0 ⊢
  slope_values [rule13_nonzero_cosine] at hc h0 ⊢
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
  refine ⟨⟨⟨hT, hd, φ0⟩, FnDeriv.tan L.fn hT rfl⟩, ⟨hd, mul_ne_zero hB D0⟩, ⟨hd, d0⟩, rfl, ?_, ?_⟩
  · clear e1 e2 us uc hT D0 N0 q h0 h2 h4
    generalize I.cos ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) = k at *
    generalize a + b * I.cos (d + e * x) + c * I.sin (d + e * x) = W at *
    field_simp
  · exact mul_ne_zero (mul_ne_zero ((inv_ne_zero N0)) (mul_ne_zero d0 (inv_ne_zero two_ne_zero))) (inv_ne_zero φ0)

theorem rule13_nonzero_cosine_v2fractional_real : CRule.HoldsFX rule13_nonzero_cosine.heads rule13_nonzero_cosine .real :=
  ⟨by simp [Supported, rule13_nonzero_cosine.heads], fun E _ => ⟨rule13_nonzero_cosine_isolated (Laws.realWith E), rule13_nonzero_cosine_substF (Laws.realWith E) openMaps_real quarterAngle_real⟩⟩

theorem rule13_nonzero_cosine_v2fractional_complex : CRule.HoldsFX rule13_nonzero_cosine.heads rule13_nonzero_cosine .complex :=
  ⟨by simp [Supported, rule13_nonzero_cosine.heads], fun E _ => ⟨rule13_nonzero_cosine_isolated (Laws.complexWith E), rule13_nonzero_cosine_substF (Laws.complexWith E) openMaps_complex quarterAngle_complex⟩⟩

theorem rule14_nonzero_sine_isolated {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule14_nonzero_sine.conditions rule14_nonzero_sine.body rule14_nonzero_sine.excluded := by
  intro env hcs t _ e he
  have hc := L.conds_of hcs
  slope_values [rule14_nonzero_sine] at hc
  obtain rfl := List.mem_singleton.1 he
  have d0 : env "e" * 2⁻¹ ≠ 0 := mul_ne_zero (by tauto) (by norm_num)
  refine (L.fn.sin_isolated (env "d" * 2⁻¹ + I.pi * 4⁻¹) d0 t).mono fun v hv => ?_
  have e : (env "d" + env "e" * v) * 2⁻¹ + I.pi * 4⁻¹ = env "d" * 2⁻¹ + I.pi * 4⁻¹ + env "e" * 2⁻¹ * v := by ring
  constructor
  · simp [DefinedF, evalF]
  · have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    simpa [evalF, zpow_neg, zpow_ofNat, h2, h4, e] using hv

theorem rule14_nonzero_sine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) (H : QuarterAngle I) :
    AntiderivSubstHoldsF I P "x" rule14_nonzero_sine.conditions (away rule14_nonzero_sine.body rule14_nonzero_sine.excluded) rule14_nonzero_sine.result rule14_nonzero_sine.integrals rule14_nonzero_sine.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rule14_nonzero_sine, away] at hc h0 ⊢
  slope_values [rule14_nonzero_sine] at hc h0 ⊢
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
  refine ⟨⟨⟨hT, hd, φ0⟩, FnDeriv.cot L.fn hT rfl⟩, ⟨hd, mul_ne_zero hB D0⟩, ⟨hd, d0⟩, rfl, ?_, ?_⟩
  · clear e1 e2 us uc hT D0 N0 q h0 h2 h4
    generalize I.sin ((d + e * x) * 2⁻¹ + I.pi * 4⁻¹) = k at *
    generalize a + b * I.cos (d + e * x) + c * I.sin (d + e * x) = W at *
    field_simp
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero N0)) (mul_ne_zero d0 (inv_ne_zero two_ne_zero))) (inv_ne_zero φ0)

theorem rule14_nonzero_sine_v2fractional_real : CRule.HoldsFX rule14_nonzero_sine.heads rule14_nonzero_sine .real :=
  ⟨by simp [Supported, rule14_nonzero_sine.heads], fun E _ => ⟨rule14_nonzero_sine_isolated (Laws.realWith E), rule14_nonzero_sine_substF (Laws.realWith E) openMaps_real quarterAngle_real⟩⟩

theorem rule14_nonzero_sine_v2fractional_complex : CRule.HoldsFX rule14_nonzero_sine.heads rule14_nonzero_sine .complex :=
  ⟨by simp [Supported, rule14_nonzero_sine.heads], fun E _ => ⟨rule14_nonzero_sine_isolated (Laws.complexWith E), rule14_nonzero_sine_substF (Laws.complexWith E) openMaps_complex quarterAngle_complex⟩⟩

theorem rule15_nonzero_cosine_isolated {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    ExcludedIsolatedF I P "x" rule15_nonzero_cosine.conditions rule15_nonzero_cosine.body rule15_nonzero_cosine.excluded := by
  intro env hcs t _ e he
  have hc := L.conds_of hcs
  slope_values [rule15_nonzero_cosine] at hc
  obtain rfl := List.mem_singleton.1 he
  have d0 : env "e" * 2⁻¹ ≠ 0 := mul_ne_zero (by tauto) (by norm_num)
  refine (L.fn.cos_isolated (env "d" * 2⁻¹) d0 t).mono fun v hv => ?_
  have e : (env "d" + env "e" * v) * 2⁻¹ = env "d" * 2⁻¹ + env "e" * 2⁻¹ * v := by ring
  constructor
  · simp [DefinedF, evalF]
  · have h2 : P.pow 2 (-1) = (2 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    have h4 : P.pow 4 (-1) = (4 : 𝕜)⁻¹ := L.pow.pow_neg_one _
    simpa [evalF, zpow_neg, zpow_ofNat, h2, h4, e] using hv

theorem rule15_nonzero_cosine_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜) (H : HalfAngle I) :
    AntiderivSubstHoldsF I P "x" rule15_nonzero_cosine.conditions (away rule15_nonzero_cosine.body rule15_nonzero_cosine.excluded) rule15_nonzero_cosine.result rule15_nonzero_cosine.integrals rule15_nonzero_cosine.substs := by
  refine L.subst_value_near hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rule15_nonzero_cosine, away] at hc h0 ⊢
  slope_values [rule15_nonzero_cosine] at hc h0 ⊢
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
  refine ⟨⟨⟨hT, hd, φ0⟩, FnDeriv.tan L.fn hT rfl⟩, ⟨⟨hd, hd⟩, mul_ne_zero hB D0⟩, ⟨hd, d0⟩, rfl, ?_, ?_⟩
  · clear e1 e2 us uc hT D0 N0 q h0 h2 h4
    generalize I.cos ((d + e * x) * 2⁻¹) = k at *
    generalize a + b * I.cos (d + e * x) + c * I.sin (d + e * x) = W at *
    field_simp
  · exact mul_ne_zero (mul_ne_zero ((inv_ne_zero N0)) (mul_ne_zero d0 (inv_ne_zero two_ne_zero))) (inv_ne_zero φ0)

theorem rule15_nonzero_cosine_v2fractional_real : CRule.HoldsFX rule15_nonzero_cosine.heads rule15_nonzero_cosine .real :=
  ⟨by simp [Supported, rule15_nonzero_cosine.heads], fun E _ => ⟨rule15_nonzero_cosine_isolated (Laws.realWith E), rule15_nonzero_cosine_substF (Laws.realWith E) openMaps_real halfAngle_real⟩⟩

theorem rule15_nonzero_cosine_v2fractional_complex : CRule.HoldsFX rule15_nonzero_cosine.heads rule15_nonzero_cosine .complex :=
  ⟨by simp [Supported, rule15_nonzero_cosine.heads], fun E _ => ⟨rule15_nonzero_cosine_isolated (Laws.complexWith E), rule15_nonzero_cosine_substF (Laws.complexWith E) openMaps_complex halfAngle_complex⟩⟩

end OSR.Rubi.S4_1_6
