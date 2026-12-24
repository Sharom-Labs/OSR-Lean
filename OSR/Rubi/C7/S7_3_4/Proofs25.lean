module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_3_4.Stated
public import OSR.Toolkit.ArctanhParts
public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.CutThinQuadratic
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.RewrittenIntegrand

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: integration by parts with a power of `a + b arctanh(c x)` or `a + b arccoth(c x)` -/

namespace OSR.Rubi.S7_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule57_listRule69Section7_3_1_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule57_listRule69Section7_3_1.conditions rule57_listRule69Section7_3_1.body rule57_listRule69Section7_3_1.result rule57_listRule69Section7_3_1.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule57_listRule69Section7_3_1] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0, c0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
  have g1 : ¬1 + -1 * env "c" * t = 0 := fun h => g4 (by linear_combination (1 + env "c" * t) * h)
  have e0 : ¬env "e" = 0 := by rw [he]; exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  have k0 : ¬env "b" * env "e" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero b0 e0) p1
  have k1 : ¬env "c" * env "d" = 0 := mul_ne_zero c0 d0
  refine ⟨_, fun _ => 1 * (env "c" * env "d")⁻¹, _, fun v z => by ring, w3.mul_const (env "b" * env "e" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p") = N
  rw [eU, he]
  have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + -1 * env "c" * t) * (1 + env "c" * t) := by ring
  rw [g5] at g4 ⊢
  have g6 := right_ne_zero_of_mul g4
  field_simp
  ring

theorem rule57_listRule69Section7_3_1_v2fractional_real : CRule.HoldsFX rule57_listRule69Section7_3_1.heads rule57_listRule69Section7_3_1 .real :=
  ⟨by simp [Supported, rule57_listRule69Section7_3_1.heads], fun E _ => rule57_listRule69Section7_3_1_by_parts (Laws.realWith E) (InvCalc.realWith E)⟩

theorem rule57_listRule69Section7_3_1_v2fractional_complex : CRule.HoldsFX rule57_listRule69Section7_3_1.heads rule57_listRule69Section7_3_1 .complex :=
  ⟨by simp [Supported, rule57_listRule69Section7_3_1.heads], fun E _ => rule57_listRule69Section7_3_1_by_parts (Laws.complexWith E) (InvCalc.complexWith E)⟩

theorem rule57_listRule49_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule57_listRule49.conditions rule57_listRule49.body rule57_listRule49.result rule57_listRule49.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule57_listRule49] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0, c0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
  have g1 : ¬1 + -1 * env "c" * t = 0 := fun h => g4 (by linear_combination (1 + env "c" * t) * h)
  have e0 : ¬env "e" = 0 := by rw [he]; exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  have k0 : ¬env "b" * env "e" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero b0 e0) p1
  have k1 : ¬env "c" * env "d" = 0 := mul_ne_zero c0 d0
  refine ⟨_, fun _ => 1 * (env "c" * env "d")⁻¹, _, fun v z => by ring, w3.mul_const (env "b" * env "e" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p") = N
  rw [eU, he]
  have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + -1 * env "c" * t) * (1 + env "c" * t) := by ring
  rw [g5] at g4 ⊢
  have g6 := right_ne_zero_of_mul g4
  field_simp
  ring

theorem rule57_listRule49_v2fractional_real : CRule.HoldsFX rule57_listRule49.heads rule57_listRule49 .real :=
  ⟨by simp [Supported, rule57_listRule49.heads], fun E _ => rule57_listRule49_by_parts (Laws.realWith E) (InvCalc.realWith E)⟩

theorem rule57_listRule49_v2fractional_complex : CRule.HoldsFX rule57_listRule49.heads rule57_listRule49 .complex :=
  ⟨by simp [Supported, rule57_listRule49.heads], fun E _ => rule57_listRule49_by_parts (Laws.complexWith E) (InvCalc.complexWith E)⟩

theorem rule58_listRule70Section7_3_1_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule58_listRule70Section7_3_1.conditions rule58_listRule70Section7_3_1.body rule58_listRule70Section7_3_1.result rule58_listRule70Section7_3_1.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule58_listRule70Section7_3_1] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
  have g1 : ¬1 + -1 * env "c" * t = 0 := fun h => g4 (by linear_combination (1 + env "c" * t) * h)
  have e0 : ¬env "e" = 0 := by rw [he]; exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  have k0 : ¬env "b" * env "e" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero b0 e0) p1
  have k1 : ¬env "c" * env "d" = 0 := mul_ne_zero c0 d0
  refine ⟨_, fun _ => 1 * (env "c" * env "d")⁻¹, _, fun v z => by ring, w3.mul_const (env "b" * env "e" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") = N
  rw [eU, he]
  have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + -1 * env "c" * t) * (1 + env "c" * t) := by ring
  rw [g5] at g4 ⊢
  have g6 := right_ne_zero_of_mul g4
  field_simp
  ring

theorem rule58_listRule70Section7_3_1_v2fractional_real : CRule.HoldsFX rule58_listRule70Section7_3_1.heads rule58_listRule70Section7_3_1 .real :=
  ⟨by simp [Supported, rule58_listRule70Section7_3_1.heads], fun E _ => rule58_listRule70Section7_3_1_by_parts (Laws.realWith E) (InvCalc.realWith E)⟩

theorem rule58_listRule70Section7_3_1_v2fractional_complex : CRule.HoldsFX rule58_listRule70Section7_3_1.heads rule58_listRule70Section7_3_1 .complex :=
  ⟨by simp [Supported, rule58_listRule70Section7_3_1.heads], fun E _ => rule58_listRule70Section7_3_1_by_parts (Laws.complexWith E) (InvCalc.complexWith E)⟩

theorem rule58_listRule50_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule58_listRule50.conditions rule58_listRule50.body rule58_listRule50.result rule58_listRule50.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule58_listRule50] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
  have g1 : ¬1 + -1 * env "c" * t = 0 := fun h => g4 (by linear_combination (1 + env "c" * t) * h)
  have e0 : ¬env "e" = 0 := by rw [he]; exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  have k0 : ¬env "b" * env "e" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero b0 e0) p1
  have k1 : ¬env "c" * env "d" = 0 := mul_ne_zero c0 d0
  refine ⟨_, fun _ => 1 * (env "c" * env "d")⁻¹, _, fun v z => by ring, w3.mul_const (env "b" * env "e" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") = N
  rw [eU, he]
  have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + -1 * env "c" * t) * (1 + env "c" * t) := by ring
  rw [g5] at g4 ⊢
  have g6 := right_ne_zero_of_mul g4
  field_simp
  ring

theorem rule58_listRule50_v2fractional_real : CRule.HoldsFX rule58_listRule50.heads rule58_listRule50 .real :=
  ⟨by simp [Supported, rule58_listRule50.heads], fun E _ => rule58_listRule50_by_parts (Laws.realWith E) (InvCalc.realWith E)⟩

theorem rule58_listRule50_v2fractional_complex : CRule.HoldsFX rule58_listRule50.heads rule58_listRule50 .complex :=
  ⟨by simp [Supported, rule58_listRule50.heads], fun E _ => rule58_listRule50_by_parts (Laws.complexWith E) (InvCalc.complexWith E)⟩

/-- `RUBI`'s rule with the other sign of its first term. -/
def rule60_corrected : CRule := {rule60 with
  id := rule60.id ++ "_corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))}

/-- The heads `rule60_corrected` uses. -/
def rule60_corrected.heads : List OSR.HeadSem := []

theorem rule60_corrected_by_parts (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule60_corrected.conditions rule60_corrected.body rule60_corrected.result rule60_corrected.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule60_corrected, rule60] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
  have k0 : ¬env "b" * env "c" * env "d" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) p1
  refine ⟨_, fun _ => -1 * 1 * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring,
    ((hasDerivAt_id' t).fun_mul w3).mul_const (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") = N
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p" + 1) = M
  rw [eU]
  field_simp
  ring

theorem rule60_corrected_v2fractional_real : CRule.HoldsFX rule60_corrected.heads rule60_corrected .real :=
  ⟨by simp [Supported, rule60_corrected.heads], fun E _ => rule60_corrected_by_parts (Laws.realWith E) (InvCalc.realWith E)⟩

theorem rule60_corrected_v2fractional_complex : CRule.HoldsFX rule60_corrected.heads rule60_corrected .complex :=
  ⟨by simp [Supported, rule60_corrected.heads], fun E _ => rule60_corrected_by_parts (Laws.complexWith E) (InvCalc.complexWith E)⟩

theorem rule128_listRule136Section7_3_1_by_parts (L : Laws I P) (ic : InvCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule128_listRule136Section7_3_1.conditions rule128_listRule136Section7_3_1.body rule128_listRule136Section7_3_1.result rule128_listRule136Section7_3_1.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule128_listRule136Section7_3_1] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0, -⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t) := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
  obtain ⟨l1, l2⟩ := hasDerivAt_ln_affine lc hl
  have k0 : ¬env "b" * env "c" * env "d" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) p1
  refine ⟨_, fun _ => -1 * env "g" * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring,
    (w3.fun_mul l2).mul_const (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") = N
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p" + 1) = M
  rw [eU]
  field_simp
  ring

theorem rule128_listRule136Section7_3_1_v2fractional_real : CRule.HoldsFX rule128_listRule136Section7_3_1.heads rule128_listRule136Section7_3_1 .real :=
  ⟨by simp [Supported, rule128_listRule136Section7_3_1.heads], fun E _ => rule128_listRule136Section7_3_1_by_parts (Laws.realWith E) (InvCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule128_listRule136Section7_3_1_v2fractional_complex : CRule.HoldsFX rule128_listRule136Section7_3_1.heads rule128_listRule136Section7_3_1 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule128_listRule136Section7_3_1.heads])
    (fun E _ env hc t hF => thin_linear (by decide) (by
      have hc := (Laws.complexWith E).conds hc
      simp only [rule128_listRule136Section7_3_1] at hc
      read_rule at hc
      exact hc.2.2.2) hF)
    fun E _ => rule128_listRule136Section7_3_1_by_parts (Laws.offLog E) (invCalc_offLog E) (LogCalc.offLog E)

theorem rule128_listRule116_by_parts (L : Laws I P) (ic : InvCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule128_listRule116.conditions rule128_listRule116.body rule128_listRule116.result rule128_listRule116.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule128_listRule116] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0, -⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t) := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
  obtain ⟨l1, l2⟩ := hasDerivAt_ln_affine lc hl
  have k0 : ¬env "b" * env "c" * env "d" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) p1
  refine ⟨_, fun _ => -1 * env "g" * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring,
    (w3.fun_mul l2).mul_const (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") = N
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p" + 1) = M
  rw [eU]
  field_simp
  ring

theorem rule128_listRule116_v2fractional_real : CRule.HoldsFX rule128_listRule116.heads rule128_listRule116 .real :=
  ⟨by simp [Supported, rule128_listRule116.heads], fun E _ => rule128_listRule116_by_parts (Laws.realWith E) (InvCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule128_listRule116_v2fractional_complex : CRule.HoldsFX rule128_listRule116.heads rule128_listRule116 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule128_listRule116.heads])
    (fun E _ env hc t hF => thin_linear (by decide) (by
      have hc := (Laws.complexWith E).conds hc
      simp only [rule128_listRule116] at hc
      read_rule at hc
      exact hc.2.2.2) hF)
    fun E _ => rule128_listRule116_by_parts (Laws.offLog E) (invCalc_offLog E) (LogCalc.offLog E)

/-- Over ℝ the two inverse functions have no value at the same point. -/
theorem rule138_by_parts (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule138.conditions rule138.body rule138.result rule138.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule138] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', m1, b0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  have hS : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hν := (hasDerivAt_arccoth_scale ic q0 hS).2
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "m") := by tauto
  have hQ : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hν (a := env "a") (b := env "b") hP
  obtain ⟨v1, v2, v3, v4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hQ
  have k0 : ¬env "b" * env "c" * env "d" * (env "m" + 1) = 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) m1
  refine ⟨_, fun _ => -1 * env "p" * (env "m" + 1)⁻¹, _, fun v z => by ring,
    (w3.fun_mul v4).mul_const (env "b" * env "c" * env "d" * (env "m" + 1))⁻¹, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "m") = N
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "m" + 1) = M
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p") = N'
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M'
  rw [eU]
  field_simp
  ring

theorem rule138_v2fractional_complex : CRule.HoldsFX rule138.heads rule138 .complex :=
  ⟨by simp [Supported, rule138.heads], fun E _ => rule138_by_parts (Laws.complexWith E) (InvCalc.complexWith E)⟩

/-- Over ℝ the two inverse functions have no value at the same point. -/
theorem rule139_by_parts (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule139.conditions rule139.body rule139.result rule139.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule139] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', m1, b0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  have hS : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hν := (hasDerivAt_arccoth_scale ic q0 hS).2
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "m") := by tauto
  have hQ : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
  obtain ⟨v1, v2, v3, v4⟩ := hasDerivAt_weight_powers L hν (a := env "a") (b := env "b") hQ
  have k0 : ¬env "b" * env "c" * env "d" * (env "m" + 1) = 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) m1
  refine ⟨_, fun _ => -1 * env "p" * (env "m" + 1)⁻¹, _, fun v z => by ring,
    (w3.fun_mul v4).mul_const (env "b" * env "c" * env "d" * (env "m" + 1))⁻¹, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "m") = N
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "m" + 1) = M
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") = N'
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M'
  rw [eU]
  field_simp
  ring

theorem rule139_v2fractional_complex : CRule.HoldsFX rule139.heads rule139 .complex :=
  ⟨by simp [Supported, rule139.heads], fun E _ => rule139_by_parts (Laws.complexWith E) (InvCalc.complexWith E)⟩

end OSR.Rubi.S7_3_4
