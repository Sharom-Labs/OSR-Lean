module

public import OSR.Rubi.C4.S4_1_6.StatedLogarithms
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.AddedTerm
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticPiFactor
public import OSR.Toolkit.LocallyConstantSums
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.6: logarithms, for ℝ and off the branch cut for ℂ -/

namespace OSR.Rubi.S4_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule28_both_signs_v2fractional_real : CRule.HoldsFX rule28_both_signs.heads rule28_both_signs .real := by
  refine ⟨by simp [Supported, rule28_both_signs.heads], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerCalc.realWith E
  have fc := FunCalc.realWith E
  simp [rule28_both_signs, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, CondF, K.pow_neg_one, K.pow_two, withExt_abs, withExt_abs_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "C" = C at *
  have hp : HasDerivAt (fun v => d + e * v) e t :=
    (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
  have hu : HasDerivAt (fun v => a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v)) (b * (-Real.sin (d + e * t) * e) + c * (Real.cos (d + e * t) * e)) t :=
    (((((Real.hasDerivAt_cos _).comp t hp).const_mul b).const_add a).add
      (((Real.hasDerivAt_sin _).comp t hp).const_mul c))
  have h0 : ∀ᶠ v in 𝓝 t, a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v) ≠ 0 := hF.mono fun v hv => K.ne_of_closed_neg_one hv
  have h1 := h0.self_of_nhds
  have hl := hu.log h0.self_of_nhds
  obtain ⟨hs, he⟩ := hcs
  have hs' : b ^ 2 + c ^ 2 ≠ 0 := hs
  refine ⟨hF, fun Φ hΦ => ⟨⟨⟨.inl ⟨he, hs⟩, h0.mono fun v hv => abs_pos.2 hv, .inl ⟨he, hs⟩⟩, .inl hs⟩, ?_⟩⟩
  have hΦ' : HasDerivAt (Φ "I1") (a + b * Real.cos (d + e * t) + c * Real.sin (d + e * t))⁻¹ t := hΦ
  refine ((((hp.const_mul (c * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))).add
    (hl.const_mul (-(b * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))))).add
    (hΦ'.const_mul ((A * (b ^ 2 + c ^ 2) + -(a * c * C)) * (b ^ 2 + c ^ 2)⁻¹))).congr_of_eventuallyEq
      (.of_forall fun v => ?_)).congr_deriv ?_
  · change c * C * (d + e * v) * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) + -(b * C * Real.log |a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v)| * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) +
      (A * (b ^ 2 + c ^ 2) + -(a * c * C)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v = c * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) * (d + e * v) +
        -(b * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) * Real.log (a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v)) +
      (A * (b ^ 2 + c ^ 2) + -(a * c * C)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v
    rw [Real.log_abs]
    ring
  · change _ = (A + C * Real.sin (d + e * t)) * (a + b * Real.cos (d + e * t) + c * Real.sin (d + e * t))⁻¹
    generalize Real.sin (d + e * t) = S at *
    generalize Real.cos (d + e * t) = K' at *
    field_simp
    ring

theorem rule28_offCut_cut (E : Ext ℂ) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule28_offCut.conditions rule28_offCut.body rule28_offCut.offCutComplex := by
  refine cutThin_of_varies fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerCalc.complexWith E
  have he := ne_of_condF hcs "e" (by simp [rule28_offCut])
  have hs : env "b" ^ 2 + env "c" ^ 2 ≠ 0 := by
    have h := hcs _ (List.mem_of_getElem? (i := 0) rfl)
    simpa [CondF, DefinedF, evalF, K.pow_two] using h
  have hbc : env "b" ≠ 0 ∨ env "c" ≠ 0 := by
    by_contra h
    push_neg at h
    exact hs (by rw [h.1, h.2]; ring)
  exact ⟨.of_forall fun v => by simp [DefinedF, evalF],
    (varies_cosine_add_sine (E := E) (t := t) (b := env "a") (d := env "d") hbc he).congr fun v => by simp [evalF]⟩

theorem rule28_offCut_v2fractional_complex : CRule.HoldsFX rule28_offCut.heads rule28_offCut .complex := by
  refine ⟨by simp [Supported, rule28_offCut.heads], fun E hE => ⟨rule28_offCut_cut E, ?_⟩⟩
  change AntiderivRecHoldsF _ _ "x" rule28_offCut.conditions (cutAway rule28_offCut.body rule28_offCut.offCutComplex)
    rule28_offCut.result rule28_offCut.integrals
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have K := PowerCalc.complexWith E
  have fc := FunCalc.complexWith E
  simp [rule28_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, CondF, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "C" = C at *
  have hp : HasDerivAt (fun v => d + e * v) e t :=
    (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
  have hu : HasDerivAt (fun v => a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) (b * (-Complex.sin (d + e * t) * e) + c * (Complex.cos (d + e * t) * e)) t :=
    (((((Complex.hasDerivAt_cos _).comp t hp).const_mul b).const_add a).add
      (((Complex.hasDerivAt_sin _).comp t hp).const_mul c))
  have h0 : ∀ᶠ v in 𝓝 t, a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v) ≠ 0 := hF.mono fun v hv => K.ne_of_closed_neg_one hv
  have h1 := h0.self_of_nhds
  have hl := hu.clog hC.self_of_nhds
  obtain ⟨hs, he⟩ := hcs
  have hs' : b ^ 2 + c ^ 2 ≠ 0 := hs
  refine ⟨hF, fun Φ hΦ => ⟨⟨⟨.inl ⟨he, hs⟩, hC.mono fun v hv => Complex.slitPlane_ne_zero hv, .inl ⟨he, hs⟩⟩, .inl hs⟩, ?_⟩⟩
  have hΦ' : HasDerivAt (Φ "I1") (a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t))⁻¹ t := hΦ
  refine ((((hp.const_mul (c * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))).add
    (hl.const_mul (-(b * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))))).add
    (hΦ'.const_mul ((A * (b ^ 2 + c ^ 2) + -(a * c * C)) * (b ^ 2 + c ^ 2)⁻¹))).congr_of_eventuallyEq
      (.of_forall fun v => ?_)).congr_deriv ?_
  · change c * C * (d + e * v) * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) + -(b * C * Complex.log (a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) +
      (A * (b ^ 2 + c ^ 2) + -(a * c * C)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v = c * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) * (d + e * v) +
        -(b * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) * Complex.log (a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) +
      (A * (b ^ 2 + c ^ 2) + -(a * c * C)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v
    ring
  · change _ = (A + C * Complex.sin (d + e * t)) * (a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t))⁻¹
    generalize Complex.sin (d + e * t) = S at *
    generalize Complex.cos (d + e * t) = K' at *
    field_simp
    ring

theorem rule29_both_signs_v2fractional_real : CRule.HoldsFX rule29_both_signs.heads rule29_both_signs .real := by
  refine ⟨by simp [Supported, rule29_both_signs.heads], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerCalc.realWith E
  have fc := FunCalc.realWith E
  simp [rule29_both_signs, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, CondF, K.pow_neg_one, K.pow_two, withExt_abs, withExt_abs_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B at *
  have hp : HasDerivAt (fun v => d + e * v) e t :=
    (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
  have hu : HasDerivAt (fun v => a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v)) (b * (-Real.sin (d + e * t) * e) + c * (Real.cos (d + e * t) * e)) t :=
    (((((Real.hasDerivAt_cos _).comp t hp).const_mul b).const_add a).add
      (((Real.hasDerivAt_sin _).comp t hp).const_mul c))
  have h0 : ∀ᶠ v in 𝓝 t, a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v) ≠ 0 := hF.mono fun v hv => K.ne_of_closed_neg_one hv
  have h1 := h0.self_of_nhds
  have hl := hu.log h0.self_of_nhds
  obtain ⟨hs, he⟩ := hcs
  have hs' : b ^ 2 + c ^ 2 ≠ 0 := hs
  refine ⟨hF, fun Φ hΦ => ⟨⟨⟨.inl ⟨he, hs⟩, h0.mono fun v hv => abs_pos.2 hv, .inl ⟨he, hs⟩⟩, .inl hs⟩, ?_⟩⟩
  have hΦ' : HasDerivAt (Φ "I1") (a + b * Real.cos (d + e * t) + c * Real.sin (d + e * t))⁻¹ t := hΦ
  refine ((((hp.const_mul (b * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))).add
    (hl.const_mul ((c * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))))).add
    (hΦ'.const_mul ((A * (b ^ 2 + c ^ 2) + -(a * b * B)) * (b ^ 2 + c ^ 2)⁻¹))).congr_of_eventuallyEq
      (.of_forall fun v => ?_)).congr_deriv ?_
  · change b * B * (d + e * v) * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) + (c * B * Real.log |a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v)| * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) +
      (A * (b ^ 2 + c ^ 2) + -(a * b * B)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v = b * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) * (d + e * v) +
        (c * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) * Real.log (a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v)) +
      (A * (b ^ 2 + c ^ 2) + -(a * b * B)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v
    rw [Real.log_abs]
    ring
  · change _ = (A + B * Real.cos (d + e * t)) * (a + b * Real.cos (d + e * t) + c * Real.sin (d + e * t))⁻¹
    generalize Real.sin (d + e * t) = S at *
    generalize Real.cos (d + e * t) = K' at *
    field_simp
    ring

theorem rule29_offCut_cut (E : Ext ℂ) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule29_offCut.conditions rule29_offCut.body rule29_offCut.offCutComplex := by
  refine cutThin_of_varies fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerCalc.complexWith E
  have he := ne_of_condF hcs "e" (by simp [rule29_offCut])
  have hs : env "b" ^ 2 + env "c" ^ 2 ≠ 0 := by
    have h := hcs _ (List.mem_of_getElem? (i := 0) rfl)
    simpa [CondF, DefinedF, evalF, K.pow_two] using h
  have hbc : env "b" ≠ 0 ∨ env "c" ≠ 0 := by
    by_contra h
    push_neg at h
    exact hs (by rw [h.1, h.2]; ring)
  exact ⟨.of_forall fun v => by simp [DefinedF, evalF],
    (varies_cosine_add_sine (E := E) (t := t) (b := env "a") (d := env "d") hbc he).congr fun v => by simp [evalF]⟩

theorem rule29_offCut_v2fractional_complex : CRule.HoldsFX rule29_offCut.heads rule29_offCut .complex := by
  refine ⟨by simp [Supported, rule29_offCut.heads], fun E hE => ⟨rule29_offCut_cut E, ?_⟩⟩
  change AntiderivRecHoldsF _ _ "x" rule29_offCut.conditions (cutAway rule29_offCut.body rule29_offCut.offCutComplex)
    rule29_offCut.result rule29_offCut.integrals
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF'
  have K := PowerCalc.complexWith E
  have fc := FunCalc.complexWith E
  simp [rule29_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, CondF, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B at *
  have hp : HasDerivAt (fun v => d + e * v) e t :=
    (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
  have hu : HasDerivAt (fun v => a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) (b * (-Complex.sin (d + e * t) * e) + c * (Complex.cos (d + e * t) * e)) t :=
    (((((Complex.hasDerivAt_cos _).comp t hp).const_mul b).const_add a).add
      (((Complex.hasDerivAt_sin _).comp t hp).const_mul c))
  have h0 : ∀ᶠ v in 𝓝 t, a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v) ≠ 0 := hF.mono fun v hv => K.ne_of_closed_neg_one hv
  have h1 := h0.self_of_nhds
  have hl := hu.clog hC.self_of_nhds
  obtain ⟨hs, he⟩ := hcs
  have hs' : b ^ 2 + c ^ 2 ≠ 0 := hs
  refine ⟨hF, fun Φ hΦ => ⟨⟨⟨.inl ⟨he, hs⟩, hC.mono fun v hv => Complex.slitPlane_ne_zero hv, .inl ⟨he, hs⟩⟩, .inl hs⟩, ?_⟩⟩
  have hΦ' : HasDerivAt (Φ "I1") (a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t))⁻¹ t := hΦ
  refine ((((hp.const_mul (b * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))).add
    (hl.const_mul ((c * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))))).add
    (hΦ'.const_mul ((A * (b ^ 2 + c ^ 2) + -(a * b * B)) * (b ^ 2 + c ^ 2)⁻¹))).congr_of_eventuallyEq
      (.of_forall fun v => ?_)).congr_deriv ?_
  · change b * B * (d + e * v) * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) + (c * B * Complex.log (a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) +
      (A * (b ^ 2 + c ^ 2) + -(a * b * B)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v = b * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) * (d + e * v) +
        (c * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) * Complex.log (a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) +
      (A * (b ^ 2 + c ^ 2) + -(a * b * B)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v
    ring
  · change _ = (A + B * Complex.cos (d + e * t)) * (a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t))⁻¹
    generalize Complex.sin (d + e * t) = S at *
    generalize Complex.cos (d + e * t) = K' at *
    field_simp
    ring

end OSR.Rubi.S4_1_6
