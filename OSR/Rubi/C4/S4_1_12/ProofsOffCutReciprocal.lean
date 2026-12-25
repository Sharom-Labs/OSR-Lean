module

public import OSR.HeadSemantics
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.Rational
public import OSR.Rubi.C4.S4_1_12.StatedOffCutReciprocal
public import OSR.Toolkit.EllipticPiFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantSubstitution
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionOpenMap

@[expose] public section

/-! # Rubi section 4.1.12: the substitution 1/x, off the branch cut -/

namespace OSR.Rubi.S4_1_12

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule63_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (hB : Bases I P rule63_offCut.conditions rule63_offCut.body F' [((.pow (.var "x") (.int (-1))), (.var "m"))]) :
    AntiderivSubstHoldsF I P "x" rule63_offCut.conditions F' rule63_offCut.result rule63_offCut.integrals rule63_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule63_offCut] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨N, rfl⟩ := hc
  obtain ⟨h1, hx, hp⟩ := hF
  have E0 := L.pow.ne_zero _ _ h1
  have e0 := left_ne_zero_of_mul E0
  have x0 := right_ne_zero_of_mul E0
  have i0 := inv_ne_zero x0
  rw [one_mul, show -1 * (N : 𝕜) = ((-N : ℤ) : 𝕜) by push_cast; ring, show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring]
  have eP : P.pow x⁻¹ ((-N : ℤ) : 𝕜) = P.pow x (N : 𝕜) := by
    rw [L.pow.pow_int, L.pow.pow_int, inv_zpow, zpow_neg, inv_inv]
  have d2 := L.pow.shift_defined _ _ 2 hz
  have t0 : 1 * (-1 * x ^ (-2 : ℤ)) ≠ 0 := mul_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (zpow_ne_zero _ x0))
  rw [eP]
  refine ⟨x0, ⟨⟨L.pow.int_defined _ _ i0, hp⟩, d2, L.alg.ne_zero _ _ d2⟩, ⟨⟨by norm_num, ⟨e0, x0⟩, h1⟩, x0, hz⟩, by ring, ?_, .inr (.inl t0)⟩
  rw [L.pow.pow_add_int _ _ _ i0]
  have p1 := L.alg.ne_zero _ _ hz
  generalize P.pow (a + b * I.sin (c + d * P.pow x (N : 𝕜))) p = Q
  rw [inv_zpow, zpow_neg, zpow_ofNat]
  generalize P.pow x⁻¹ m = Y at *
  generalize P.pow (e * x) m = Z at *
  field_simp

theorem rule63_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule63_offCut.conditions rule63_offCut.body rule63_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have h0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v hv => by
    slope_values [rule63_offCut] at hv
    exact right_ne_zero_of_mul (L.pow.ne_zero _ _ hv.1)
  exact ⟨h0.mono fun v hv => by slope_values [rule63_offCut]; try exact hv,
    ((Varies.inv (Varies.var t) h0)).congr fun v => by slope_values [rule63_offCut]⟩

theorem rule63_offCut_v2fractional_complex : CRule.HoldsFX rule63_offCut.heads rule63_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule63_offCut.heads]) rule63_offCut_cut
    fun E => rule63_offCut_holdsF (Laws.complexWith E) openMaps_complex (bases_complex E _ _ _ _ _ (by simp [rule63_offCut]))

theorem rule64_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hM : OpenMaps 𝕜)
    (hB : Bases I P rule64_offCut.conditions rule64_offCut.body F' [((.pow (.var "x") (.int (-1))), (.var "m"))]) :
    AntiderivSubstHoldsF I P "x" rule64_offCut.conditions F' rule64_offCut.result rule64_offCut.integrals rule64_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule64_offCut] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨N, rfl⟩ := hc
  obtain ⟨h1, hx, hp⟩ := hF
  have E0 := L.pow.ne_zero _ _ h1
  have e0 := left_ne_zero_of_mul E0
  have x0 := right_ne_zero_of_mul E0
  have i0 := inv_ne_zero x0
  rw [one_mul, show -1 * (N : 𝕜) = ((-N : ℤ) : 𝕜) by push_cast; ring, show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring]
  have eP : P.pow x⁻¹ ((-N : ℤ) : 𝕜) = P.pow x (N : 𝕜) := by
    rw [L.pow.pow_int, L.pow.pow_int, inv_zpow, zpow_neg, inv_inv]
  have d2 := L.pow.shift_defined _ _ 2 hz
  have t0 : 1 * (-1 * x ^ (-2 : ℤ)) ≠ 0 := mul_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (zpow_ne_zero _ x0))
  rw [eP]
  refine ⟨x0, ⟨⟨L.pow.int_defined _ _ i0, hp⟩, d2, L.alg.ne_zero _ _ d2⟩, ⟨⟨by norm_num, ⟨e0, x0⟩, h1⟩, x0, hz⟩, by ring, ?_, .inr (.inl t0)⟩
  rw [L.pow.pow_add_int _ _ _ i0]
  have p1 := L.alg.ne_zero _ _ hz
  generalize P.pow (a + b * I.cos (c + d * P.pow x (N : 𝕜))) p = Q
  rw [inv_zpow, zpow_neg, zpow_ofNat]
  generalize P.pow x⁻¹ m = Y at *
  generalize P.pow (e * x) m = Z at *
  field_simp

theorem rule64_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule64_offCut.conditions rule64_offCut.body rule64_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have h0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v hv => by
    slope_values [rule64_offCut] at hv
    exact right_ne_zero_of_mul (L.pow.ne_zero _ _ hv.1)
  exact ⟨h0.mono fun v hv => by slope_values [rule64_offCut]; try exact hv,
    ((Varies.inv (Varies.var t) h0)).congr fun v => by slope_values [rule64_offCut]⟩

theorem rule64_offCut_v2fractional_complex : CRule.HoldsFX rule64_offCut.heads rule64_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule64_offCut.heads]) rule64_offCut_cut
    fun E => rule64_offCut_holdsF (Laws.complexWith E) openMaps_complex (bases_complex E _ _ _ _ _ (by simp [rule64_offCut]))

end OSR.Rubi.S4_1_12
