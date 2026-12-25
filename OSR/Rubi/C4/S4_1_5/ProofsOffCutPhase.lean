module

public import OSR.HeadSemantics
public import OSR.Heads.Atan2
public import OSR.Rubi.C4.S4_1_5.StatedOffCutPhase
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

/-! # Rubi section 4.1.5: one cosine with a phase, off the branch cut -/

namespace OSR.Rubi.S4_1_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule8_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (A : PhaseCalc I ⟨"rubi1", "Atan2"⟩)
    (hB : Bases I P rule8_offCut.conditions rule8_offCut.body F' [((.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 2)) (.int (-1)))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule8_offCut.conditions F' rule8_offCut.result rule8_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule8_offCut] at hc hF hz ⊢
  have hd : I.ext.headDefined ⟨"rubi1", "Atan2"⟩ [env "a", env "b"] := by
    have := hc.1
    simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at this
    exact this
  replace hc := hc.2
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hr, h0⟩ := A.dom _ _ hd
  have r0 := L.root_ne hr h0
  have hw : I.cos (c + d * x + -1 * I.ext.head ⟨"rubi1", "Atan2"⟩ [a, b]) =
      (a * I.cos (c + d * x) + b * I.sin (c + d * x)) * (I.root (a ^ 2 + b ^ 2) 2)⁻¹ := by
    rw [neg_one_mul, ← A.cos_sub a b (c + d * x) h0]
    field_simp
  rw [hw]
  have W0 := L.pow.ne_zero _ _ hF
  exact ⟨⟨hd, hz⟩, ⟨⟨W0, hF⟩, ⟨W0, h0, hr⟩, hz⟩, by ring, inv_mul_cancel_right₀ (L.alg.ne_zero _ _ hz) _⟩

theorem rule8_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex [OSR.Heads.atan2]) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule8_offCut.conditions rule8_offCut.body rule8_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  slope_values [rule8_offCut] at hc hF
  have hd : E.headDefined ⟨"rubi1", "Atan2"⟩ [env "a", env "b"] := by
    have := hc.1
    simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at this
    exact this
  obtain ⟨hr, h0⟩ := (PhaseCalc.complex hE).dom _ _ hd
  have hxy : env "a" ≠ 0 ∨ env "b" ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact h0 (by rw [h.1, h.2]; ring)
  have hρ : (Interp.complex.withExt E).root (env "a" ^ 2 + env "b" ^ 2) 2 ≠ 0 := L.root_ne hr h0
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rule8_offCut]; tauto,
    ((varies_cosine_add_sine (E := E) (t := t) (b := 0) (d := env "c") hxy (show env "d" ≠ 0 by tauto)).const_mul (inv_ne_zero (show (Interp.complex.withExt E).root (env "a" ^ 2 + env "b" ^ 2) 2 ≠ 0 by tauto))).congr fun v => by slope_values [rule8_offCut]; ring⟩

theorem rule8_offCut_v2fractional_complex : CRule.HoldsFX rule8_offCut.heads rule8_offCut .complex := by
  refine ⟨atan2_supported_complex, fun E hE => ⟨rule8_offCut_cut E hE, ?_⟩⟩
  exact rule8_offCut_holdsF (Laws.complexWith E) (PhaseCalc.complex hE) (bases_complex E _ _ _ [] _ (by simp [rule8_offCut]))

theorem rule8_offCut_v2fractional_real : CRule.HoldsFX rule8_offCut.heads rule8_offCut .real := by
  refine ⟨atan2_supported_real, fun E hE => rule8_offCut_holdsF (Laws.realWith E) (PhaseCalc.real hE) (bases_real E _ _ [] _ fun env hc x hN _ z hz => ?_)⟩
  have L := Laws.realWith E
  have hF := hN.self_of_nhds
  obtain rfl := List.mem_singleton.1 hz
  slope_values [rule8_offCut] at hc hN hF ⊢
  have hd : E.headDefined ⟨"rubi1", "Atan2"⟩ [env "a", env "b"] := by
    have := hc.1
    simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at this
    exact this
  obtain ⟨hr, h0⟩ := (PhaseCalc.real hE).dom _ _ hd
  have hρ : 0 < (Interp.real.withExt E).root (env "a" ^ 2 + env "b" ^ 2) 2 := by
    rw [show (Interp.real.withExt E).root (env "a" ^ 2 + env "b" ^ 2) 2 = √(env "a" ^ 2 + env "b" ^ 2) from real_root_two _]
    exact Real.sqrt_pos.2 (lt_of_le_of_ne ((real_rootDefined_two _).1 hr) (Ne.symm h0))
  rcases hF with h | ⟨h, k, hk⟩
  · exact .inl (mul_pos h (inv_pos.2 hρ))
  · exact .inr ⟨mul_ne_zero h (inv_ne_zero hρ.ne'), k, hk⟩

end OSR.Rubi.S4_1_5
