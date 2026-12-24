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

/-! # Rubi section 7.3.4: the inverse function as two logarithms, and sums, for every value of the parameters -/

namespace OSR.Rubi.S7_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule45_listRule59Section7_3_1_logarithms [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" rule45_listRule59Section7_3_1.conditions rule45_listRule59Section7_3_1.body rule45_listRule59Section7_3_1.result rule45_listRule59Section7_3_1.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule45_listRule59Section7_3_1] at hc ht ⊢
  read_rule at hc ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + 1 * (env "c" * t) = 1 + (env "c" * t) := by ring
  have s2 : 1 + -1 * (env "c" * t) = 1 + -(env "c" * t) := by ring
  have s3 : 1 + -1 * 1 * (env "c" * t) = 1 + -(env "c" * t) := by ring
  have s4 : 1 + -1 * env "c" * t = 1 + -(env "c" * t) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  simp only [s1, s2, s3, s4, e]
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rule45_listRule59Section7_3_1_v2fractional_real : CRule.HoldsFX rule45_listRule59Section7_3_1.heads rule45_listRule59Section7_3_1 .real :=
  ⟨by simp [Supported, rule45_listRule59Section7_3_1.heads], fun E _ => rule45_listRule59Section7_3_1_logarithms (Laws.realWith E) (InvValues.realWith E)⟩

theorem rule45_listRule59Section7_3_1_v2fractional_complex : CRule.HoldsFX rule45_listRule59Section7_3_1.heads rule45_listRule59Section7_3_1 .complex :=
  ⟨by simp [Supported, rule45_listRule59Section7_3_1.heads], fun E _ => rule45_listRule59Section7_3_1_logarithms (Laws.complexWith E) (InvValues.complexWith E)⟩

theorem rule45_listRule39_logarithms [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" rule45_listRule39.conditions rule45_listRule39.body rule45_listRule39.result rule45_listRule39.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule45_listRule39] at hc ht ⊢
  read_rule at hc ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + 1 * (env "c" * t) = 1 + (env "c" * t) := by ring
  have s2 : 1 + -1 * (env "c" * t) = 1 + -(env "c" * t) := by ring
  have s3 : 1 + -1 * 1 * (env "c" * t) = 1 + -(env "c" * t) := by ring
  have s4 : 1 + -1 * env "c" * t = 1 + -(env "c" * t) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  simp only [s1, s2, s3, s4, e]
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rule45_listRule39_v2fractional_real : CRule.HoldsFX rule45_listRule39.heads rule45_listRule39 .real :=
  ⟨by simp [Supported, rule45_listRule39.heads], fun E _ => rule45_listRule39_logarithms (Laws.realWith E) (InvValues.realWith E)⟩

theorem rule45_listRule39_v2fractional_complex : CRule.HoldsFX rule45_listRule39.heads rule45_listRule39 .complex :=
  ⟨by simp [Supported, rule45_listRule39.heads], fun E _ => rule45_listRule39_logarithms (Laws.complexWith E) (InvValues.complexWith E)⟩

theorem rule46_logarithms [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule46] at hc ht ⊢
  read_rule at hc ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh ((env "c" * t)⁻¹) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + 1 * ((env "c" * t)⁻¹) = 1 + ((env "c" * t)⁻¹) := by ring
  have s2 : 1 + -1 * ((env "c" * t)⁻¹) = 1 + -((env "c" * t)⁻¹) := by ring
  have s3 : 1 + -1 * 1 * ((env "c" * t)⁻¹) = 1 + -((env "c" * t)⁻¹) := by ring
  have s4 : 1 + -1 * (env "c" * t)⁻¹ = 1 + -((env "c" * t)⁻¹) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  simp only [s1, s2, s3, s4, e]
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun E _ => rule46_logarithms (Laws.realWith E) (InvValues.realWith E)⟩

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨by simp [Supported, rule46.heads], fun E _ => rule46_logarithms (Laws.complexWith E) (InvValues.complexWith E)⟩

theorem rule140_source_logarithms [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" rule140_source.conditions rule140_source.body rule140_source.result rule140_source.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule140_source] at hc ht ⊢
  read_rule at hc ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh (env "a" * t) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + 1 * (env "a" * t) = 1 + (env "a" * t) := by ring
  have s2 : 1 + -1 * (env "a" * t) = 1 + -(env "a" * t) := by ring
  have s3 : 1 + -1 * 1 * (env "a" * t) = 1 + -(env "a" * t) := by ring
  have s4 : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  simp only [s1, s2, s3, s4, e]
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rule140_source_v2fractional_real : CRule.HoldsFX rule140_source.heads rule140_source .real :=
  ⟨by simp [Supported, rule140_source.heads], fun E _ => rule140_source_logarithms (Laws.realWith E) (InvValues.realWith E)⟩

theorem rule140_source_v2fractional_complex : CRule.HoldsFX rule140_source.heads rule140_source .complex :=
  ⟨by simp [Supported, rule140_source.heads], fun E _ => rule140_source_logarithms (Laws.complexWith E) (InvValues.complexWith E)⟩

theorem rule141_logarithms [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" rule141.conditions rule141.body rule141.result rule141.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule141] at hc ht ⊢
  read_rule at hc ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh ((env "a" * t)⁻¹) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + 1 * ((env "a" * t)⁻¹) = 1 + ((env "a" * t)⁻¹) := by ring
  have s2 : 1 + -1 * ((env "a" * t)⁻¹) = 1 + -((env "a" * t)⁻¹) := by ring
  have s3 : 1 + -1 * 1 * ((env "a" * t)⁻¹) = 1 + -((env "a" * t)⁻¹) := by ring
  have s4 : 1 + -1 * (env "a" * t)⁻¹ = 1 + -((env "a" * t)⁻¹) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  simp only [s1, s2, s3, s4, e]
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rule141_v2fractional_real : CRule.HoldsFX rule141.heads rule141 .real :=
  ⟨by simp [Supported, rule141.heads], fun E _ => rule141_logarithms (Laws.realWith E) (InvValues.realWith E)⟩

theorem rule141_v2fractional_complex : CRule.HoldsFX rule141.heads rule141 .complex :=
  ⟨by simp [Supported, rule141.heads], fun E _ => rule141_logarithms (Laws.complexWith E) (InvValues.complexWith E)⟩

theorem rule142_listRule150Section7_3_1_logarithms [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" rule142_listRule150Section7_3_1.conditions rule142_listRule150Section7_3_1.body rule142_listRule150Section7_3_1.result rule142_listRule150Section7_3_1.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule142_listRule150Section7_3_1] at hc ht ⊢
  read_rule at hc ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + 1 * (env "c" * P.pow t (env "n")) = 1 + (env "c" * P.pow t (env "n")) := by ring
  have s2 : 1 + -1 * (env "c" * P.pow t (env "n")) = 1 + -(env "c" * P.pow t (env "n")) := by ring
  have s3 : 1 + -1 * 1 * (env "c" * P.pow t (env "n")) = 1 + -(env "c" * P.pow t (env "n")) := by ring
  have s4 : 1 + -1 * env "c" * P.pow t (env "n") = 1 + -(env "c" * P.pow t (env "n")) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  simp only [s1, s2, s3, s4, e]
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rule142_listRule150Section7_3_1_v2fractional_real : CRule.HoldsFX rule142_listRule150Section7_3_1.heads rule142_listRule150Section7_3_1 .real :=
  ⟨by simp [Supported, rule142_listRule150Section7_3_1.heads], fun E _ => rule142_listRule150Section7_3_1_logarithms (Laws.realWith E) (InvValues.realWith E)⟩

theorem rule142_listRule150Section7_3_1_v2fractional_complex : CRule.HoldsFX rule142_listRule150Section7_3_1.heads rule142_listRule150Section7_3_1 .complex :=
  ⟨by simp [Supported, rule142_listRule150Section7_3_1.heads], fun E _ => rule142_listRule150Section7_3_1_logarithms (Laws.complexWith E) (InvValues.complexWith E)⟩

theorem rule142_listRule130_logarithms [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" rule142_listRule130.conditions rule142_listRule130.body rule142_listRule130.result rule142_listRule130.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule142_listRule130] at hc ht ⊢
  read_rule at hc ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + 1 * (env "c" * P.pow t (env "n")) = 1 + (env "c" * P.pow t (env "n")) := by ring
  have s2 : 1 + -1 * (env "c" * P.pow t (env "n")) = 1 + -(env "c" * P.pow t (env "n")) := by ring
  have s3 : 1 + -1 * 1 * (env "c" * P.pow t (env "n")) = 1 + -(env "c" * P.pow t (env "n")) := by ring
  have s4 : 1 + -1 * env "c" * P.pow t (env "n") = 1 + -(env "c" * P.pow t (env "n")) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  simp only [s1, s2, s3, s4, e]
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rule142_listRule130_v2fractional_real : CRule.HoldsFX rule142_listRule130.heads rule142_listRule130 .real :=
  ⟨by simp [Supported, rule142_listRule130.heads], fun E _ => rule142_listRule130_logarithms (Laws.realWith E) (InvValues.realWith E)⟩

theorem rule142_listRule130_v2fractional_complex : CRule.HoldsFX rule142_listRule130.heads rule142_listRule130 .complex :=
  ⟨by simp [Supported, rule142_listRule130.heads], fun E _ => rule142_listRule130_logarithms (Laws.complexWith E) (InvValues.complexWith E)⟩

theorem rule48_listRule62Section7_3_1_sum [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule48_listRule62Section7_3_1.conditions rule48_listRule62Section7_3_1.body rule48_listRule62Section7_3_1.result rule48_listRule62Section7_3_1.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule48_listRule62Section7_3_1] at hc ht ⊢
  read_rule at hc ht ⊢
  refine ⟨fun _ => 0, fun _ => env "a", fun _ => env "b", 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  ring

theorem rule48_listRule62Section7_3_1_v2fractional_real : CRule.HoldsFX rule48_listRule62Section7_3_1.heads rule48_listRule62Section7_3_1 .real :=
  ⟨by simp [Supported, rule48_listRule62Section7_3_1.heads], fun E _ => rule48_listRule62Section7_3_1_sum (Laws.realWith E)⟩

theorem rule48_listRule62Section7_3_1_v2fractional_complex : CRule.HoldsFX rule48_listRule62Section7_3_1.heads rule48_listRule62Section7_3_1 .complex :=
  ⟨by simp [Supported, rule48_listRule62Section7_3_1.heads], fun E _ => rule48_listRule62Section7_3_1_sum (Laws.complexWith E)⟩

theorem rule48_listRule42_sum [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule48_listRule42.conditions rule48_listRule42.body rule48_listRule42.result rule48_listRule42.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule48_listRule42] at hc ht ⊢
  read_rule at hc ht ⊢
  refine ⟨fun _ => 0, fun _ => env "a", fun _ => env "b", 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  ring

theorem rule48_listRule42_v2fractional_real : CRule.HoldsFX rule48_listRule42.heads rule48_listRule42 .real :=
  ⟨by simp [Supported, rule48_listRule42.heads], fun E _ => rule48_listRule42_sum (Laws.realWith E)⟩

theorem rule48_listRule42_v2fractional_complex : CRule.HoldsFX rule48_listRule42.heads rule48_listRule42 .complex :=
  ⟨by simp [Supported, rule48_listRule42.heads], fun E _ => rule48_listRule42_sum (Laws.complexWith E)⟩

theorem rule151_listRule159Section7_3_1_sum [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule151_listRule159Section7_3_1.conditions rule151_listRule159Section7_3_1.body rule151_listRule159Section7_3_1.result rule151_listRule159Section7_3_1.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule151_listRule159Section7_3_1] at hc ht ⊢
  read_rule at hc ht ⊢
  refine ⟨fun _ => 0, fun _ => env "a", fun _ => env "b", 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  ring

theorem rule151_listRule159Section7_3_1_v2fractional_real : CRule.HoldsFX rule151_listRule159Section7_3_1.heads rule151_listRule159Section7_3_1 .real :=
  ⟨by simp [Supported, rule151_listRule159Section7_3_1.heads], fun E _ => rule151_listRule159Section7_3_1_sum (Laws.realWith E)⟩

theorem rule151_listRule159Section7_3_1_v2fractional_complex : CRule.HoldsFX rule151_listRule159Section7_3_1.heads rule151_listRule159Section7_3_1 .complex :=
  ⟨by simp [Supported, rule151_listRule159Section7_3_1.heads], fun E _ => rule151_listRule159Section7_3_1_sum (Laws.complexWith E)⟩

theorem rule151_listRule139_sum [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule151_listRule139.conditions rule151_listRule139.body rule151_listRule139.result rule151_listRule139.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule151_listRule139] at hc ht ⊢
  read_rule at hc ht ⊢
  refine ⟨fun _ => 0, fun _ => env "a", fun _ => env "b", 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  ring

theorem rule151_listRule139_v2fractional_real : CRule.HoldsFX rule151_listRule139.heads rule151_listRule139 .real :=
  ⟨by simp [Supported, rule151_listRule139.heads], fun E _ => rule151_listRule139_sum (Laws.realWith E)⟩

theorem rule151_listRule139_v2fractional_complex : CRule.HoldsFX rule151_listRule139.heads rule151_listRule139 .complex :=
  ⟨by simp [Supported, rule151_listRule139.heads], fun E _ => rule151_listRule139_sum (Laws.complexWith E)⟩

theorem rule153_listRule161Section7_3_1_sum [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule153_listRule161Section7_3_1.conditions rule153_listRule161Section7_3_1.body rule153_listRule161Section7_3_1.result rule153_listRule161Section7_3_1.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule153_listRule161Section7_3_1] at hc ht ⊢
  read_rule at hc ht ⊢
  refine ⟨fun _ => 0, fun _ => env "d", fun _ => env "e", 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  ring

theorem rule153_listRule161Section7_3_1_v2fractional_real : CRule.HoldsFX rule153_listRule161Section7_3_1.heads rule153_listRule161Section7_3_1 .real :=
  ⟨by simp [Supported, rule153_listRule161Section7_3_1.heads], fun E _ => rule153_listRule161Section7_3_1_sum (Laws.realWith E)⟩

theorem rule153_listRule161Section7_3_1_v2fractional_complex : CRule.HoldsFX rule153_listRule161Section7_3_1.heads rule153_listRule161Section7_3_1 .complex :=
  ⟨by simp [Supported, rule153_listRule161Section7_3_1.heads], fun E _ => rule153_listRule161Section7_3_1_sum (Laws.complexWith E)⟩

theorem rule153_listRule141_sum [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule153_listRule141.conditions rule153_listRule141.body rule153_listRule141.result rule153_listRule141.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule153_listRule141] at hc ht ⊢
  read_rule at hc ht ⊢
  refine ⟨fun _ => 0, fun _ => env "d", fun _ => env "e", 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  ring

theorem rule153_listRule141_v2fractional_real : CRule.HoldsFX rule153_listRule141.heads rule153_listRule141 .real :=
  ⟨by simp [Supported, rule153_listRule141.heads], fun E _ => rule153_listRule141_sum (Laws.realWith E)⟩

theorem rule153_listRule141_v2fractional_complex : CRule.HoldsFX rule153_listRule141.heads rule153_listRule141 .complex :=
  ⟨by simp [Supported, rule153_listRule141.heads], fun E _ => rule153_listRule141_sum (Laws.complexWith E)⟩

end OSR.Rubi.S7_3_4
