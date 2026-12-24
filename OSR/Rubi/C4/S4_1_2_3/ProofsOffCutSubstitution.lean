module

public import OSR.Rubi.C4.S4_1_2_3.StatedOffCutSubstitution
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantSubstitution
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionOpenMap
public import OSR.Toolkit.VariesTrigonometricSquares

@[expose] public section

/-! # Rubi section 4.1.2.3: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi.S4_1_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule24_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule24_offCut.conditions rule24_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule24_offCut.conditions F' rule24_offCut.result
      rule24_offCut.integrals rule24_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule24_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m + -1 * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (↑j0 + 2⁻¹) := by linear_combination hj0
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (g * I.sin (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.sin (e + f * x)) ((↑j0 + 2⁻¹)) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (a + -1 * b * I.sin (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + -1 * b * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-j0) (2⁻¹) h2 h2 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have dr0 : I.rootDefined (a + b * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 d0 (by norm_num)
  have ds0 := L.root_sq _ dr0
  have dn0 := L.root_ne dr0 n2
  have dp0 := L.pow_half _ n2
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have x2 : a + b * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : a + b * I.sin (e + f * x) = (a + b * I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 x2; grind) | grind)
  have N0 : a + b * I.sin (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x2
  have y0_2 : ((a + b * I.sin (e + f * x)) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((a + b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have b1 : a + b * I.sin (e + f * x) = (a + b * I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 x2; grind) | grind)
  have N1 : a + b * I.sin (e + f * x) ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x2
  have y1_2 : ((a + b * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((-j0) : ℤ) = ((a + b * I.sin (e + f * x)) ^ j0) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K1 : (a + b * I.sin (e + f * x)) ^ ((-j0) : ℤ) = (((a + b * I.sin (e + f * x)) ^ j0) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-j0) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_2])
  have i0 : P.powDefined (a + b * I.sin (e + f * x)) ((↑j0 + 2⁻¹) + -1 * 2⁻¹) := by
    have := L.pow.int_defined (a + b * I.sin (e + f * x)) (j0) (by first | exact N0 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j0 : ℤ)) : 𝕜) = (↑j0 + 2⁻¹) + -1 * 2⁻¹ by push_cast; ring] at this
  have fi0 := L.alg.ne_zero _ _ i0
  have k0 : P.pow (a + b * I.sin (e + f * x)) ((↑j0 + 2⁻¹) + -1 * 2⁻¹) = (a + b * I.sin (e + f * x)) ^ (j0 : ℤ) := by
    rw [show ((↑j0 + 2⁻¹) + -1 * 2⁻¹ : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 rel0 n1 n2 n3 zn1; grind)
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [(dp0.symm).trans e0]
     try simp only [k0]
     try simp only [zp1, dp0]
     try simp only [K1]
     have hX0 := zpow_ne_zero j0 x2
     generalize (a + b * I.sin (e + f * x)) ^ j0 = X0 at *
     generalize P.pow (g * I.sin (e + f * x)) (p) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x)) ((↑j0 + 2⁻¹)) = Q1 at *
     generalize P.pow (c + d * I.sin (e + f * x)) (n) = Q2 at *
     generalize hB3 : a + -1 * b * I.sin (e + f * x) = B3 at *
     generalize hB1 : a + b * I.sin (e + f * x) = B1 at *
     generalize hB2 : c + d * I.sin (e + f * x) = B2 at *
     generalize hB0 : g * I.sin (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, ds0]
     field_simp
     try simp only [zs1, ds0]
     first
       | done
       | ring1
       | (clear * - q0 rel0 cc0 cs0 cz0 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 rel0 p1 p2 cc0 cs0 cz0 hB0 hB1 hB2 hB3 zs1 ds0 n1 n2 n3 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0]; try simp only [k0]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule24_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule24_offCut.conditions rule24_offCut.body rule24_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule24_offCut] at hc' hF
  simp only [rule24_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule24_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rule24_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule24_offCut_v2fractional_complex : CRule.HoldsFX rule24_offCut.heads rule24_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule24_offCut.heads]) rule24_offCut_cut
    fun E => rule24_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule24_offCut]))

end OSR.Rubi.S4_1_2_3
