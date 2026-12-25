module

public import OSR.HeadSemantics
public import OSR.Heads.Atan2
public import OSR.Rubi.C4.S4_1_6.StatedOffCutPhase
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantSums
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.Phase
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricRadicands

@[expose] public section

/-! # Rubi section 4.1.6: one cosine with a phase, off the branch cut -/

namespace OSR.Rubi.S4_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule8_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (A : PhaseCalc I ⟨"rubi1", "Atan2"⟩)
    (hB : Bases I P rule8_offCut.conditions rule8_offCut.body F' [((.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2))) (.int (-1)))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule8_offCut.conditions F' rule8_offCut.result rule8_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule8_offCut] at hc hF hz ⊢
  have hd : I.ext.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by
    have := hc.1
    simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at this
    exact this
  replace hc := hc.2
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨D0, σ0, e0⟩ := hc
  obtain ⟨hr, h0⟩ := A.dom _ _ hd
  have hw : a * (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ + I.root (b ^ 2 + c ^ 2) 2 * (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ *
      I.cos (d + e * x + -1 * I.ext.head ⟨"rubi1", "Atan2"⟩ [b, c]) =
      (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) * (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ := by
    rw [neg_one_mul]
    linear_combination (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ * A.cos_sub b c (d + e * x) h0
  rw [hw]
  have Y0 := L.pow.ne_zero _ _ hz
  have hY := L.root_of_half _ _ 1 hz (by norm_num)
  have Y1 := L.root_ne hY Y0
  have W0 := left_ne_zero_of_mul Y0
  exact ⟨⟨⟨σ0, ⟨hr, σ0⟩, hd⟩, hY⟩, ⟨⟨W0, hF⟩, ⟨W0, σ0⟩, hY⟩, by ring, inv_mul_cancel_right₀ Y1 _⟩

theorem rule8_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex [OSR.Heads.atan2]) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule8_offCut.conditions rule8_offCut.body rule8_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule8_offCut] at hc hF
  have hd : E.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by
    have := hc.1
    simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at this
    exact this
  obtain ⟨hr, h0⟩ := (PhaseCalc.complex hE).dom _ _ hd
  have hxy : env "b" ≠ 0 ∨ env "c" ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact h0 (by rw [h.1, h.2]; ring)
  have hρ : (Interp.complex.withExt E).root (env "b" ^ 2 + env "c" ^ 2) 2 ≠ 0 := L.root_ne hr h0
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rule8_offCut]; tauto,
    ((varies_cosine_add_sine (E := E) (t := t) (b := env "a") (d := env "d") hxy (show env "e" ≠ 0 by tauto)).const_mul (inv_ne_zero (show env "a" + (Interp.complex.withExt E).root (env "b" ^ 2 + env "c" ^ 2) 2 ≠ 0 by tauto))).congr fun v => by slope_values [rule8_offCut]; ring⟩

theorem rule8_offCut_v2fractional_complex : CRule.HoldsFX rule8_offCut.heads rule8_offCut .complex := by
  refine ⟨atan2_supported_complex, fun E hE => ⟨rule8_offCut_cut E hE, ?_⟩⟩
  exact rule8_offCut_holdsF (Laws.complexWith E) (PhaseCalc.complex hE) (bases_complex E _ _ _ [] _ (by simp [rule8_offCut]))

theorem rule8_offCut_v2fractional_real : CRule.HoldsFX rule8_offCut.heads rule8_offCut .real := by
  refine ⟨atan2_supported_real, fun E hE => rule8_offCut_holdsF (Laws.realWith E) (PhaseCalc.real hE) (bases_real E _ _ [] _ fun env hc x hN _ z hz => ?_)⟩
  have L := Laws.realWith E
  have hF := hN.self_of_nhds
  obtain rfl := List.mem_singleton.1 hz
  slope_values [rule8_offCut] at hc hN hF ⊢
  have A := PhaseCalc.real hE
  have hd : E.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by
    have := hc.1
    simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at this
    exact this
  replace hc := hc.2
  obtain ⟨hr, h0⟩ := A.dom _ _ hd
  have hρ : (Interp.real.withExt E).root (env "b" ^ 2 + env "c" ^ 2) 2 ^ 2 = env "b" ^ 2 + env "c" ^ 2 := L.root_sq _ hr
  have hρ0 : 0 ≤ (Interp.real.withExt E).root (env "b" ^ 2 + env "c" ^ 2) 2 := by
    rw [show (Interp.real.withExt E).root (env "b" ^ 2 + env "c" ^ 2) 2 = √(env "b" ^ 2 + env "c" ^ 2) from real_root_two _]
    exact Real.sqrt_nonneg _
  have hw := fun v => A.cos_sub (env "b") (env "c") (env "d" + env "e" * v) h0
  have W1 := (TrigNear.realWith E).cos_ne (a := env "a") (b := (Interp.real.withExt E).root (env "b" ^ 2 + env "c" ^ 2) 2)
    (c := env "d" + -(Interp.real.withExt E).ext.head ⟨"rubi1", "Atan2"⟩ [env "b", env "c"]) (d := env "e") (t := x)
    (hN.mono fun v hv => by
      rw [show env "d" + -(Interp.real.withExt E).ext.head ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] + env "e" * v =
        env "d" + env "e" * v + -(Interp.real.withExt E).ext.head ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] by ring, hw v, ← add_assoc]
      exact hv) (by rw [hρ]; intro h; exact hc.1 (by linear_combination h)) (.inl (by tauto))
  rw [show env "d" + -(Interp.real.withExt E).ext.head ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] + env "e" * x =
        env "d" + env "e" * x + -(Interp.real.withExt E).ext.head ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] by ring, hw x, ← add_assoc] at W1
  have W2 := lt_of_le_of_ne ((real_rootDefined_two _).1 hF) (Ne.symm W1)
  have h1 := Real.cos_le_one (env "d" + env "e" * x + -(Interp.real.withExt E).ext.head ⟨"rubi1", "Atan2"⟩ [env "b", env "c"])
  have h2 := hw x
  change _ * Real.cos _ = _ at h2
  exact .inl (mul_pos W2 (inv_pos.2 (by nlinarith [mul_le_mul_of_nonneg_left h1 hρ0])))

theorem rule18_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (A : PhaseCalc I ⟨"rubi1", "Atan2"⟩)
    (hB : Bases I P rule18_offCut.conditions rule18_offCut.body F' [((.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 2))) (.int (-1)))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule18_offCut.conditions F' rule18_offCut.result rule18_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule18_offCut] at hc hF hz ⊢
  have hd : I.ext.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by
    have := hc.1
    simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at this
    exact this
  replace hc := hc.2
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨σ0, e0⟩ := hc
  obtain ⟨hr, h0⟩ := A.dom _ _ hd
  have hw : a * (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ + I.root (b ^ 2 + c ^ 2) 2 * (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ *
      I.cos (d + e * x + -1 * I.ext.head ⟨"rubi1", "Atan2"⟩ [b, c]) =
      (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) * (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ := by
    rw [neg_one_mul]
    linear_combination (a + I.root (b ^ 2 + c ^ 2) 2)⁻¹ * A.cos_sub b c (d + e * x) h0
  rw [hw]
  have Y0 := L.pow.ne_zero _ _ hz
  have hY := L.root_of_half _ _ 1 hz (by norm_num)
  have Y1 := L.root_ne hY Y0
  have W0 := left_ne_zero_of_mul Y0
  refine ⟨⟨⟨⟨σ0, ⟨hr, σ0⟩, hd⟩, hY⟩, Y1⟩, ⟨⟨⟨W0, σ0⟩, hY⟩, W0, hF.1⟩, by ring, ?_⟩
  have W1 := hF.2
  generalize I.root (_ * _) 2 = Y at *
  field_simp

theorem rule18_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex [OSR.Heads.atan2]) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule18_offCut.conditions rule18_offCut.body rule18_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule18_offCut] at hc hF
  have hd : E.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by
    have := hc.1
    simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at this
    exact this
  obtain ⟨hr, h0⟩ := (PhaseCalc.complex hE).dom _ _ hd
  have hxy : env "b" ≠ 0 ∨ env "c" ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact h0 (by rw [h.1, h.2]; ring)
  have hρ : (Interp.complex.withExt E).root (env "b" ^ 2 + env "c" ^ 2) 2 ≠ 0 := L.root_ne hr h0
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rule18_offCut]; tauto,
    ((varies_cosine_add_sine (E := E) (t := t) (b := env "a") (d := env "d") hxy (show env "e" ≠ 0 by tauto)).const_mul (inv_ne_zero (show env "a" + (Interp.complex.withExt E).root (env "b" ^ 2 + env "c" ^ 2) 2 ≠ 0 by tauto))).congr fun v => by slope_values [rule18_offCut]; ring⟩

theorem rule18_offCut_v2fractional_complex : CRule.HoldsFX rule18_offCut.heads rule18_offCut .complex := by
  refine ⟨atan2_supported_complex, fun E hE => ⟨rule18_offCut_cut E hE, ?_⟩⟩
  exact rule18_offCut_holdsF (Laws.complexWith E) (PhaseCalc.complex hE) (bases_complex E _ _ _ [] _ (by simp [rule18_offCut]))

theorem rule18_offCut_v2fractional_real : CRule.HoldsFX rule18_offCut.heads rule18_offCut .real := by
  refine ⟨atan2_supported_real, fun E hE => rule18_offCut_holdsF (Laws.realWith E) (PhaseCalc.real hE) (bases_real E _ _ [] _ fun env hc x hN _ z hz => ?_)⟩
  have L := Laws.realWith E
  have hF := hN.self_of_nhds
  obtain rfl := List.mem_singleton.1 hz
  slope_values [rule18_offCut] at hc hN hF ⊢
  have A := PhaseCalc.real hE
  have hd : E.headDefined ⟨"rubi1", "Atan2"⟩ [env "b", env "c"] := by
    have := hc.1
    simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at this
    exact this
  replace hc := hc.2
  obtain ⟨hr, h0⟩ := A.dom _ _ hd
  have hρ : (Interp.real.withExt E).root (env "b" ^ 2 + env "c" ^ 2) 2 ^ 2 = env "b" ^ 2 + env "c" ^ 2 := L.root_sq _ hr
  have hρ0 : 0 ≤ (Interp.real.withExt E).root (env "b" ^ 2 + env "c" ^ 2) 2 := by
    rw [show (Interp.real.withExt E).root (env "b" ^ 2 + env "c" ^ 2) 2 = √(env "b" ^ 2 + env "c" ^ 2) from real_root_two _]
    exact Real.sqrt_nonneg _
  have hw := fun v => A.cos_sub (env "b") (env "c") (env "d" + env "e" * v) h0
  have W2 := lt_of_le_of_ne ((real_rootDefined_two _).1 hF.1) (fun h => hF.2 (by rw [← h]; exact (real_root_two 0).trans Real.sqrt_zero))
  have h1 := Real.cos_le_one (env "d" + env "e" * x + -(Interp.real.withExt E).ext.head ⟨"rubi1", "Atan2"⟩ [env "b", env "c"])
  have h2 := hw x
  change _ * Real.cos _ = _ at h2
  exact .inl (mul_pos W2 (inv_pos.2 (by nlinarith [mul_le_mul_of_nonneg_left h1 hρ0])))

end OSR.Rubi.S4_1_6
