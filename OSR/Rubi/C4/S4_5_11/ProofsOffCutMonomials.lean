module

public import OSR.HeadSemantics
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.Rational
public import OSR.Rubi.C4.S4_5_11.StatedOffCutMonomials
public import OSR.Toolkit.EllipticPiFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantSubstitution
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionOpenMap

@[expose] public section

/-! # Rubi section 4.5.11: powers of e x and x, off the branch cut -/

namespace OSR.Rubi.S4_5_11

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule13_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hB : Bases I P rule13_offCut.conditions rule13_offCut.body F' [((.var "x"), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule13_offCut.conditions F' rule13_offCut.result rule13_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule13_offCut] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hk, j, hj⟩ := hc
  obtain ⟨h1, ⟨hx, hs⟩, hp⟩ := hF
  have E0 := L.pow.ne_zero _ _ h1
  have e0 := left_ne_zero_of_mul E0
  have x0 := right_ne_zero_of_mul E0
  simp only [hj, show m + -1 * (j : 𝕜) = m + ((-j : ℤ) : 𝕜) by push_cast; ring]
  refine ⟨⟨hz, ⟨hx, hs⟩, hp⟩, ⟨⟨⟨e0, hk, L.pow.int_defined _ _ e0⟩, ⟨e0, x0⟩, hk, L.pow.shift_defined _ _ _ h1⟩, x0, hk, L.pow.shift_defined _ _ _ hz⟩, by ring, ?_⟩
  rw [L.pow.pow_add_int _ _ _ E0, L.pow.pow_add_int _ _ _ x0, L.pow.pow_int, mul_zpow, zpow_neg, zpow_neg]
  have z1 := zpow_ne_zero j e0
  have z2 := zpow_ne_zero j x0
  have p1 := L.alg.ne_zero _ _ hz
  generalize P.pow (a + b * I.fn .sec (c + d * P.pow x n)) p = Q
  field_simp

theorem rule13_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule13_offCut.conditions rule13_offCut.body rule13_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have h0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v hv => by
    slope_values [rule13_offCut] at hv
    exact right_ne_zero_of_mul (L.pow.ne_zero _ _ hv.1)
  exact ⟨h0.mono fun v hv => by slope_values [rule13_offCut]; try exact hv,
    (Varies.var t).congr fun v => by slope_values [rule13_offCut]⟩

theorem rule13_offCut_v2fractional_complex : CRule.HoldsFX rule13_offCut.heads rule13_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule13_offCut.heads]) rule13_offCut_cut (.inl rfl)
    fun E => rule13_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule13_offCut]))

theorem rule14_offCut_holdsF {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hB : Bases I P rule14_offCut.conditions rule14_offCut.body F' [((.var "x"), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule14_offCut.conditions F' rule14_offCut.result rule14_offCut.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rule14_offCut] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hk, j, hj⟩ := hc
  obtain ⟨h1, ⟨hx, hs⟩, hp⟩ := hF
  have E0 := L.pow.ne_zero _ _ h1
  have e0 := left_ne_zero_of_mul E0
  have x0 := right_ne_zero_of_mul E0
  simp only [hj, show m + -1 * (j : 𝕜) = m + ((-j : ℤ) : 𝕜) by push_cast; ring]
  refine ⟨⟨hz, ⟨hx, hs⟩, hp⟩, ⟨⟨⟨e0, hk, L.pow.int_defined _ _ e0⟩, ⟨e0, x0⟩, hk, L.pow.shift_defined _ _ _ h1⟩, x0, hk, L.pow.shift_defined _ _ _ hz⟩, by ring, ?_⟩
  rw [L.pow.pow_add_int _ _ _ E0, L.pow.pow_add_int _ _ _ x0, L.pow.pow_int, mul_zpow, zpow_neg, zpow_neg]
  have z1 := zpow_ne_zero j e0
  have z2 := zpow_ne_zero j x0
  have p1 := L.alg.ne_zero _ _ hz
  generalize P.pow (a + b * I.fn .csc (c + d * P.pow x n)) p = Q
  field_simp

theorem rule14_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule14_offCut.conditions rule14_offCut.body rule14_offCut.offCutComplex := by
  have L := Laws.complexWith E
  refine cutThin_bases fun env hc t _ hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have h0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v hv => by
    slope_values [rule14_offCut] at hv
    exact right_ne_zero_of_mul (L.pow.ne_zero _ _ hv.1)
  exact ⟨h0.mono fun v hv => by slope_values [rule14_offCut]; try exact hv,
    (Varies.var t).congr fun v => by slope_values [rule14_offCut]⟩

theorem rule14_offCut_v2fractional_complex : CRule.HoldsFX rule14_offCut.heads rule14_offCut .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule14_offCut.heads]) rule14_offCut_cut (.inl rfl)
    fun E => rule14_offCut_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule14_offCut]))

end OSR.Rubi.S4_5_11
