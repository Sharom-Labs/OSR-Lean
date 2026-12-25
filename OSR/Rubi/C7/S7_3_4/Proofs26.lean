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

/-! # Rubi section 7.3.4: integration by parts with `d + e ln(f + g x²)` -/

namespace OSR.Rubi.S7_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule146_listRule154Section7_3_1_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule146_listRule154Section7_3_1.conditions rule146_listRule154Section7_3_1.body rule146_listRule154Section7_3_1.result rule146_listRule154Section7_3_1.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule146_listRule154Section7_3_1] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_even lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g", fun _ => -1 * env "b" * env "c", _, fun v z₁ z₂ => by ring,
    ((hasDerivAt_id' t).fun_mul t2).fun_mul t1, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  field_simp
  ring

theorem rule146_listRule154Section7_3_1_v2fractional_real : CRule.HoldsFX rule146_listRule154Section7_3_1.heads rule146_listRule154Section7_3_1 .real :=
  ⟨by simp [Supported, rule146_listRule154Section7_3_1.heads], fun E _ => rule146_listRule154Section7_3_1_by_parts (Laws.realWith E) (InvCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule146_listRule154Section7_3_1_v2fractional_complex : CRule.HoldsFX rule146_listRule154Section7_3_1.heads rule146_listRule154Section7_3_1 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule146_listRule154Section7_3_1.heads])
    (fun E _ env hc t hF => thin_quadratic (by decide) (by
      have hc := (Laws.complexWith E).conds hc
      simp only [rule146_listRule154Section7_3_1] at hc
      read_rule at hc
      exact hc) hF)
    fun E _ => rule146_listRule154Section7_3_1_by_parts (Laws.offLog E) (invCalc_offLog E) (LogCalc.offLog E)

theorem rule146_listRule134_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule146_listRule134.conditions rule146_listRule134.body rule146_listRule134.result rule146_listRule134.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule146_listRule134] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_even lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g", fun _ => -1 * env "b" * env "c", _, fun v z₁ z₂ => by ring,
    ((hasDerivAt_id' t).fun_mul t2).fun_mul t1, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  field_simp
  ring

theorem rule146_listRule134_v2fractional_real : CRule.HoldsFX rule146_listRule134.heads rule146_listRule134 .real :=
  ⟨by simp [Supported, rule146_listRule134.heads], fun E _ => rule146_listRule134_by_parts (Laws.realWith E) (InvCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule146_listRule134_v2fractional_complex : CRule.HoldsFX rule146_listRule134.heads rule146_listRule134 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule146_listRule134.heads])
    (fun E _ env hc t hF => thin_quadratic (by decide) (by
      have hc := (Laws.complexWith E).conds hc
      simp only [rule146_listRule134] at hc
      read_rule at hc
      exact hc) hF)
    fun E _ => rule146_listRule134_by_parts (Laws.offLog E) (invCalc_offLog E) (LogCalc.offLog E)

theorem rule147_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule147.conditions rule147.body rule147.result rule147.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule147] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_even lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g", fun _ => -1 * env "b" * env "c", _, fun v z₁ z₂ => by ring,
    ((hasDerivAt_id' t).fun_mul t2).fun_mul t1, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  field_simp
  ring

theorem rule147_v2fractional_real : CRule.HoldsFX rule147.heads rule147 .real :=
  ⟨by simp [Supported, rule147.heads], fun E _ => rule147_by_parts (Laws.realWith E) (InvCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule147_v2fractional_complex : CRule.HoldsFX rule147.heads rule147 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule147.heads])
    (fun E _ env hc t hF => thin_quadratic (by decide) (by
      have hc := (Laws.complexWith E).conds hc
      simp only [rule147] at hc
      read_rule at hc
      exact hc) hF)
    fun E _ => rule147_by_parts (Laws.offLog E) (invCalc_offLog E) (LogCalc.offLog E)

theorem rule154_listRule162Section7_3_1_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule154_listRule162Section7_3_1.conditions rule154_listRule162Section7_3_1.body rule154_listRule162Section7_3_1.result rule154_listRule162Section7_3_1.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule154_listRule162Section7_3_1] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_even lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨m1, -⟩ := hc
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3, x4, x5⟩ := power_shifts L hx
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹, fun _ => -1 * env "b" * env "c" * (env "m" + 1)⁻¹, _,
    fun v z₁ z₂ => by ring, ((x5.fun_mul t2).fun_mul t1).mul_const (env "m" + 1)⁻¹, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [x3, x4]
  generalize P.pow t (env "m") = X
  field_simp
  ring

theorem rule154_listRule162Section7_3_1_v2fractional_real : CRule.HoldsFX rule154_listRule162Section7_3_1.heads rule154_listRule162Section7_3_1 .real :=
  ⟨by simp [Supported, rule154_listRule162Section7_3_1.heads], fun E _ => rule154_listRule162Section7_3_1_by_parts (Laws.realWith E) (InvCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule154_listRule162Section7_3_1_v2fractional_complex : CRule.HoldsFX rule154_listRule162Section7_3_1.heads rule154_listRule162Section7_3_1 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule154_listRule162Section7_3_1.heads])
    (fun E _ env hc t hF => thin_quadratic (by decide) (by
      have hc := (Laws.complexWith E).conds hc
      simp only [rule154_listRule162Section7_3_1] at hc
      read_rule at hc
      exact hc.2) hF)
    fun E _ => rule154_listRule162Section7_3_1_by_parts (Laws.offLog E) (invCalc_offLog E) (LogCalc.offLog E)

theorem rule154_listRule142_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule154_listRule142.conditions rule154_listRule142.body rule154_listRule142.result rule154_listRule142.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule154_listRule142] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_even lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨m1, -⟩ := hc
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3, x4, x5⟩ := power_shifts L hx
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹, fun _ => -1 * env "b" * env "c" * (env "m" + 1)⁻¹, _,
    fun v z₁ z₂ => by ring, ((x5.fun_mul t2).fun_mul t1).mul_const (env "m" + 1)⁻¹, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [x3, x4]
  generalize P.pow t (env "m") = X
  field_simp
  ring

theorem rule154_listRule142_v2fractional_real : CRule.HoldsFX rule154_listRule142.heads rule154_listRule142 .real :=
  ⟨by simp [Supported, rule154_listRule142.heads], fun E _ => rule154_listRule142_by_parts (Laws.realWith E) (InvCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule154_listRule142_v2fractional_complex : CRule.HoldsFX rule154_listRule142.heads rule154_listRule142 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule154_listRule142.heads])
    (fun E _ env hc t hF => thin_quadratic (by decide) (by
      have hc := (Laws.complexWith E).conds hc
      simp only [rule154_listRule142] at hc
      read_rule at hc
      exact hc.2) hF)
    fun E _ => rule154_listRule142_by_parts (Laws.offLog E) (invCalc_offLog E) (LogCalc.offLog E)

theorem rule155_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule155.conditions rule155.body rule155.result rule155.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule155] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_even lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨m1, -⟩ := hc
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3, x4, x5⟩ := power_shifts L hx
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹, fun _ => -1 * env "b" * env "c" * (env "m" + 1)⁻¹, _,
    fun v z₁ z₂ => by ring, ((x5.fun_mul t2).fun_mul t1).mul_const (env "m" + 1)⁻¹, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [x3, x4]
  generalize P.pow t (env "m") = X
  field_simp
  ring

theorem rule155_v2fractional_real : CRule.HoldsFX rule155.heads rule155 .real :=
  ⟨by simp [Supported, rule155.heads], fun E _ => rule155_by_parts (Laws.realWith E) (InvCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule155_v2fractional_complex : CRule.HoldsFX rule155.heads rule155 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule155.heads])
    (fun E _ env hc t hF => thin_quadratic (by decide) (by
      have hc := (Laws.complexWith E).conds hc
      simp only [rule155] at hc
      read_rule at hc
      exact hc.2) hF)
    fun E _ => rule155_by_parts (Laws.offLog E) (invCalc_offLog E) (LogCalc.offLog E)

theorem rule160_listRule164Section7_3_1_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule160_listRule164Section7_3_1.conditions rule160_listRule164Section7_3_1.body rule160_listRule164Section7_3_1.result rule160_listRule164Section7_3_1.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule160_listRule164Section7_3_1] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_even lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨hg', g0⟩ := hc
  have hg : env "g" = -(env "c" ^ 2 * env "f") := by linear_combination hg'
  have c0 : ¬env "c" = 0 := fun h => g0 (by rw [hg, h]; ring)
  have f0 : ¬env "f" = 0 := fun h => g0 (by rw [hg, h]; ring)
  have k0 : ¬2 * env "g" = 0 := mul_ne_zero two_ne_zero g0
  refine ⟨_, fun _ => env "b" * (env "c")⁻¹, fun _ => env "b" * env "c" * env "e", _, fun v z₁ z₂ => by ring,
    (((l2.fun_mul t2).fun_mul (t1.fun_pow 2)).mul_const (2 * env "g")⁻¹).fun_add
      ((((hasDerivAt_pow 2 t).const_mul (-1 * env "e")).fun_mul (t1.fun_pow 2)).mul_const (2 : 𝕜)⁻¹),
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  have eU : env "f" + env "g" * t ^ 2 = env "f" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [hg]; ring
  have h2 : ¬(2 : 𝕜) = 0 := two_ne_zero
  rw [eU] at l1 ⊢
  rw [hg]
  push_cast
  generalize I.ln _ = A
  generalize I.fn .arctanh _ = B
  generalize eW : 1 + -1 * env "c" ^ 2 * t ^ 2 = W at g4 ⊢
  field_simp
  rw [← eW]
  ring

theorem rule160_listRule164Section7_3_1_v2fractional_real : CRule.HoldsFX rule160_listRule164Section7_3_1.heads rule160_listRule164Section7_3_1 .real :=
  ⟨by simp [Supported, rule160_listRule164Section7_3_1.heads], fun E _ => rule160_listRule164Section7_3_1_by_parts (Laws.realWith E) (InvCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule160_listRule164Section7_3_1_v2fractional_complex : CRule.HoldsFX rule160_listRule164Section7_3_1.heads rule160_listRule164Section7_3_1 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule160_listRule164Section7_3_1.heads])
    (fun E _ env hc t hF => thin_quadratic (by decide) (by
      have hc := (Laws.complexWith E).conds hc
      simp only [rule160_listRule164Section7_3_1] at hc
      read_rule at hc
      exact .inl hc.2) hF)
    fun E _ => rule160_listRule164Section7_3_1_by_parts (Laws.offLog E) (invCalc_offLog E) (LogCalc.offLog E)

theorem rule160_listRule144_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule160_listRule144.conditions rule160_listRule144.body rule160_listRule144.result rule160_listRule144.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule160_listRule144] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_even lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨hg', g0⟩ := hc
  have hg : env "g" = -(env "c" ^ 2 * env "f") := by linear_combination hg'
  have c0 : ¬env "c" = 0 := fun h => g0 (by rw [hg, h]; ring)
  have f0 : ¬env "f" = 0 := fun h => g0 (by rw [hg, h]; ring)
  have k0 : ¬2 * env "g" = 0 := mul_ne_zero two_ne_zero g0
  refine ⟨_, fun _ => env "b" * (env "c")⁻¹, fun _ => env "b" * env "c" * env "e", _, fun v z₁ z₂ => by ring,
    (((l2.fun_mul t2).fun_mul (t1.fun_pow 2)).mul_const (2 * env "g")⁻¹).fun_add
      ((((hasDerivAt_pow 2 t).const_mul (-1 * env "e")).fun_mul (t1.fun_pow 2)).mul_const (2 : 𝕜)⁻¹),
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  have eU : env "f" + env "g" * t ^ 2 = env "f" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [hg]; ring
  have h2 : ¬(2 : 𝕜) = 0 := two_ne_zero
  rw [eU] at l1 ⊢
  rw [hg]
  push_cast
  generalize I.ln _ = A
  generalize I.fn .arctanh _ = B
  generalize eW : 1 + -1 * env "c" ^ 2 * t ^ 2 = W at g4 ⊢
  field_simp
  rw [← eW]
  ring

theorem rule160_listRule144_v2fractional_real : CRule.HoldsFX rule160_listRule144.heads rule160_listRule144 .real :=
  ⟨by simp [Supported, rule160_listRule144.heads], fun E _ => rule160_listRule144_by_parts (Laws.realWith E) (InvCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule160_listRule144_v2fractional_complex : CRule.HoldsFX rule160_listRule144.heads rule160_listRule144 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule160_listRule144.heads])
    (fun E _ env hc t hF => thin_quadratic (by decide) (by
      have hc := (Laws.complexWith E).conds hc
      simp only [rule160_listRule144] at hc
      read_rule at hc
      exact .inl hc.2) hF)
    fun E _ => rule160_listRule144_by_parts (Laws.offLog E) (invCalc_offLog E) (LogCalc.offLog E)

theorem rule161_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule161.conditions rule161.body rule161.result rule161.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule161] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_even lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨hg', g0⟩ := hc
  have hg : env "g" = -(env "c" ^ 2 * env "f") := by linear_combination hg'
  have f0 : ¬env "f" = 0 := fun h => g0 (by rw [hg, h]; ring)
  have k0 : ¬2 * env "g" = 0 := mul_ne_zero two_ne_zero g0
  refine ⟨_, fun _ => env "b" * (env "c")⁻¹, fun _ => env "b" * env "c" * env "e", _, fun v z₁ z₂ => by ring,
    (((l2.fun_mul t2).fun_mul (t1.fun_pow 2)).mul_const (2 * env "g")⁻¹).fun_add
      ((((hasDerivAt_pow 2 t).const_mul (-1 * env "e")).fun_mul (t1.fun_pow 2)).mul_const (2 : 𝕜)⁻¹),
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  have eU : env "f" + env "g" * t ^ 2 = env "f" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [hg]; ring
  have h2 : ¬(2 : 𝕜) = 0 := two_ne_zero
  rw [eU] at l1 ⊢
  rw [hg]
  push_cast
  generalize I.ln _ = A
  generalize I.fn .arctanh _ = B
  generalize eW : 1 + -1 * env "c" ^ 2 * t ^ 2 = W at g4 ⊢
  field_simp
  rw [← eW]
  ring

theorem rule161_v2fractional_real : CRule.HoldsFX rule161.heads rule161 .real :=
  ⟨by simp [Supported, rule161.heads], fun E _ => rule161_by_parts (Laws.realWith E) (InvCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule161_v2fractional_complex : CRule.HoldsFX rule161.heads rule161 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule161.heads])
    (fun E _ env hc t hF => thin_quadratic (by decide) (by
      have hc := (Laws.complexWith E).conds hc
      simp only [rule161] at hc
      read_rule at hc
      exact .inl hc.2) hF)
    fun E _ => rule161_by_parts (Laws.offLog E) (invCalc_offLog E) (LogCalc.offLog E)

end OSR.Rubi.S7_3_4
