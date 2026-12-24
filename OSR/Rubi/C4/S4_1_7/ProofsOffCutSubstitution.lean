module

public import OSR.Rubi.C4.S4_1_7.StatedOffCutSubstitution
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

/-! # Rubi section 4.1.7: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi.S4_1_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule17_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule17_offCut.conditions rule17_offCut.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule17_offCut.conditions F' rule17_offCut.result
      rule17_offCut.integrals rule17_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule17_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (I.cos (e + f * x) ^ 2) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  have hb0 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬f = 0 := by first | assumption | grind
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 n1 zn1; grind)
  have gh1 := L.alg.ne_zero _ _ h1
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [zp1]
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q0 at *
     generalize hB0 : a + b * I.sin (e + f * x) ^ 2 = B0 at *
     generalize hB1 : I.cos (e + f * x) ^ 2 = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1]
     field_simp
     try simp only [zs1]
     first
       | done
       | ring1
       | (clear * - q0 cz0 hB0 hB1; grind)
       | grind
       | (clear * - q0 p0 cz0 hB0 hB1 zs1 n1 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule17_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule17_offCut.conditions rule17_offCut.body rule17_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule17_offCut] at hc' hF
  simp only [rule17_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule17_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (varies_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rule17_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule17_offCut_v2fractional_complex : CRule.HoldsFX rule17_offCut.heads rule17_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule17_offCut.heads]) rule17_offCut_cut
    fun E => rule17_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule17_offCut]))

theorem rule20_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule20_offCut.conditions rule20_offCut.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule20_offCut.conditions F' rule20_offCut.result
      rule20_offCut.integrals rule20_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule20_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (I.sin (e + f * x)) ((2 * ↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.sin (e + f * x)) ((2 * ↑j0)) = (I.sin (e + f * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (I.cos (e + f * x) ^ 2) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  have hb0 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬f = 0 := by first | assumption | grind
  have x0 : I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : I.ext.fn "ff" [e, f] ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.sin (e + f * x) = (I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x3; grind) | grind)
  have N0 : I.sin (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x0
  have y0_0 : ((I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K0 : (I.sin (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_0])
  have b1 : I.ext.fn "ff" [e, f] = (I.ext.fn "ff" [e, f]) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x3; grind) | grind)
  have N1 : I.ext.fn "ff" [e, f] ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x3
  have y1_3 : ((I.ext.fn "ff" [e, f]) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = ((I.ext.fn "ff" [e, f]) ^ j0) ^ (2 : ℤ) * (I.ext.fn "ff" [e, f]) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K1 : (I.ext.fn "ff" [e, f]) ^ ((2 * j0 + 1) : ℤ) = (((I.ext.fn "ff" [e, f]) ^ j0) ^ (2 : ℤ) * (I.ext.fn "ff" [e, f]) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_3])
  have b2 : I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹ = (I.sin (e + f * x)) ^ (1 : ℤ) * (I.ext.fn "ff" [e, f]) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x3; grind) | grind)
  have N2 : I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹ ≠ 0 := by rw [b2]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x3)
  have y2_0 : ((I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y2_3 : ((I.ext.fn "ff" [e, f]) ^ (-1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.ext.fn "ff" [e, f]) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K2 : (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ ((2 * j0) : ℤ) = (((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ)) * (((I.ext.fn "ff" [e, f]) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_0, y2_3])
  have i1 : P.powDefined (I.ext.fn "ff" [e, f]) ((2 * ↑j0) + 1) := by
    have := L.pow.int_defined (I.ext.fn "ff" [e, f]) ((2 * j0 + 1)) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + 1) : ℤ)) : 𝕜) = (2 * ↑j0) + 1 by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (I.ext.fn "ff" [e, f]) ((2 * ↑j0) + 1) = (I.ext.fn "ff" [e, f]) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0) + 1 : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have i2 : P.powDefined (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ((2 * ↑j0)) := by
    have := L.pow.int_defined (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ((2 * j0)) (by first | exact N2 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0) : ℤ)) : 𝕜) = (2 * ↑j0) by push_cast; ring] at this
  have fi2 := L.alg.ne_zero _ _ i2
  have k2 : P.pow (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ((2 * ↑j0)) = (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 n1 n2 zn1; grind)
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k0, k1, k2]
     try simp only [zp1]
     try simp only [K0, K1, K2]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (e + f * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x3
     generalize (I.ext.fn "ff" [e, f]) ^ j0 = X1 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q0 at *
     generalize hB1 : a + b * I.sin (e + f * x) ^ 2 = B1 at *
     generalize hB2 : I.cos (e + f * x) ^ 2 = B2 at *
     generalize hB0 : I.sin (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1]
     field_simp
     try simp only [zs1]
     first
       | done
       | ring1
       | (clear * - q0 cz0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 p0 cz0 hB0 hB1 hB2 zs1 n1 n2 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1, k2]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule20_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule20_offCut.conditions rule20_offCut.body rule20_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule20_offCut] at hc' hF
  simp only [rule20_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule20_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (varies_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rule20_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule20_offCut_v2fractional_complex : CRule.HoldsFX rule20_offCut.heads rule20_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule20_offCut.heads]) rule20_offCut_cut
    fun E => rule20_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule20_offCut]))

theorem rule21_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule21_offCut.conditions rule21_offCut.body F'
      [((.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))]) :
    AntiderivSubstHoldsF I P "x" rule21_offCut.conditions F' rule21_offCut.result
      rule21_offCut.integrals rule21_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule21_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  generalize I.ext.fn "k" [(m + -1) * P.pow 2 (-1)] = K at *
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (d * I.sin (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (I.sin (e + f * x) ^ 2) ((m + -1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-2 * j - 1) (2 * ((m + -1) * 2⁻¹ + -1 * ↑j)) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (-j) ((m + -1) * 2⁻¹ + -1 * ↑j) z1 z1 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have hb0 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.cos (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : a + b + -1 * b * I.ext.fn "ff" [e, f] ^ 2 * (I.cos (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬d = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have x0 : I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : d ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : d = (d) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x0 x3; grind) | grind)
  have N0 : d ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x3
  have y0_3 : ((d) ^ (1 : ℤ)) ^ ((2 * j + 1) : ℤ) = ((d) ^ j) ^ (2 : ℤ) * (d) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K0 : (d) ^ ((2 * j + 1) : ℤ) = (((d) ^ j) ^ (2 : ℤ) * (d) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_3])
  have b1 : d * I.sin (e + f * x) = (I.sin (e + f * x)) ^ (1 : ℤ) * (d) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x0 x3; grind) | grind)
  have N1 : d * I.sin (e + f * x) ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x3)
  have y1_0 : ((I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((-2 * j - 1) : ℤ) = ((I.sin (e + f * x)) ^ j) ^ (-2 : ℤ) * (I.sin (e + f * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y1_3 : ((d) ^ (1 : ℤ)) ^ ((-2 * j - 1) : ℤ) = ((d) ^ j) ^ (-2 : ℤ) * (d) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K1 : (d * I.sin (e + f * x)) ^ ((-2 * j - 1) : ℤ) = (((I.sin (e + f * x)) ^ j) ^ (-2 : ℤ) * (I.sin (e + f * x)) ^ (-1 : ℤ)) * (((d) ^ j) ^ (-2 : ℤ) * (d) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-2 * j - 1) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_0, y1_3])
  have b2 : I.sin (e + f * x) ^ 2 = (I.sin (e + f * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x0 x3; grind) | grind)
  have N2 : I.sin (e + f * x) ^ 2 ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x0
  have y2_0 : ((I.sin (e + f * x)) ^ (2 : ℤ)) ^ ((-j) : ℤ) = ((I.sin (e + f * x)) ^ j) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K2 : (I.sin (e + f * x) ^ 2) ^ ((-j) : ℤ) = (((I.sin (e + f * x)) ^ j) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-j) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_0])
  have i0 : P.powDefined (d) (2 * ↑j + 1) := by
    have := L.pow.int_defined (d) ((2 * j + 1)) (by first | exact N0 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j + 1) : ℤ)) : 𝕜) = 2 * ↑j + 1 by push_cast; ring] at this
  have fi0 := L.alg.ne_zero _ _ i0
  have k0 : P.pow (d) (2 * ↑j + 1) = (d) ^ ((2 * j + 1) : ℤ) := by
    rw [show (2 * ↑j + 1 : 𝕜) = (((2 * j + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : d ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gz1 := L.alg.ne_zero _ _ z1
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [k0]
     try simp only [K0, K1, K2]
     have hX0 := zpow_ne_zero j x0
     generalize (I.sin (e + f * x)) ^ j = X0 at *
     have hX1 := zpow_ne_zero j x3
     generalize (d) ^ j = X1 at *
     generalize P.pow (d * I.sin (e + f * x)) (m) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q1 at *
     generalize P.pow (I.sin (e + f * x) ^ 2) ((m + -1) * 2⁻¹) = Q2 at *
     generalize hB1 : a + b * I.sin (e + f * x) ^ 2 = B1 at *
     generalize hB0 : d * I.sin (e + f * x) = B0 at *
     generalize hB2 : I.sin (e + f * x) ^ 2 = B2 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     first
       | done
       | ring1
       | (clear * - q0 cc0 cs0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 p0 p1 cc0 cs0 hB0 hB1 hB2 n1 n2 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [k0]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule21_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule21_offCut.conditions rule21_offCut.body rule21_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule21_offCut] at hc' hF
  simp only [rule21_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule21_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (varies_sine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rule21_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule21_offCut_v2fractional_complex : CRule.HoldsFX rule21_offCut.heads rule21_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule21_offCut.heads]) rule21_offCut_cut
    fun E => rule21_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule21_offCut]))

theorem rule24_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule24_offCut.conditions rule24_offCut.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule24_offCut.conditions F' rule24_offCut.result
      rule24_offCut.integrals rule24_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule24_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (I.cos (e + f * x)) ((2 * ↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.cos (e + f * x)) ((2 * ↑j0)) = (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (I.cos (e + f * x) ^ 2) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (j0 - 1) (((2 * ↑j0) + -1) * 2⁻¹) z1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have hb0 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬f = 0 := by first | assumption | grind
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x1; grind) | grind)
  have N0 : I.cos (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
  have y0_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_1])
  have b1 : I.cos (e + f * x) ^ 2 = (I.cos (e + f * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x1; grind) | grind)
  have N1 : I.cos (e + f * x) ^ 2 ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x1
  have y1_1 : ((I.cos (e + f * x)) ^ (2 : ℤ)) ^ ((j0 - 1) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) * (I.cos (e + f * x)) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K1 : (I.cos (e + f * x) ^ 2) ^ ((j0 - 1) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) * (I.cos (e + f * x)) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_1])
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 n1 n2 zn1; grind)
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try simp only [k0]
     try simp only [zp1]
     try simp only [K0, K1]
     have hX0 := zpow_ne_zero j0 x1
     generalize (I.cos (e + f * x)) ^ j0 = X0 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q0 at *
     generalize hB1 : a + b * I.sin (e + f * x) ^ 2 = B1 at *
     generalize hB2 : I.cos (e + f * x) ^ 2 = B2 at *
     generalize hB0 : I.cos (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1]
     field_simp
     try simp only [zs1]
     first
       | done
       | ring1
       | (clear * - q0 cz0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 p0 cz0 hB0 hB1 hB2 zs1 n1 n2 zn1; grind))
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
    (varies_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rule24_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule24_offCut_v2fractional_complex : CRule.HoldsFX rule24_offCut.heads rule24_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule24_offCut.heads]) rule24_offCut_cut
    fun E => rule24_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule24_offCut]))

theorem rule25_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule25_offCut.conditions rule25_offCut.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))]) :
    AntiderivSubstHoldsF I P "x" rule25_offCut.conditions F' rule25_offCut.result
      rule25_offCut.integrals rule25_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule25_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  generalize I.ext.fn "k" [(m + -1) * P.pow 2 (-1)] = K at *
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (d * I.cos (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) ((m + -1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-2 * j - 1) (2 * ((m + -1) * 2⁻¹ + -1 * ↑j)) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (-j) ((m + -1) * 2⁻¹ + -1 * ↑j) z1 z1 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have hb0 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬d = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : d ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : d = (d) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x1 x3; grind) | grind)
  have N0 : d ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x3
  have y0_3 : ((d) ^ (1 : ℤ)) ^ ((2 * j + 1) : ℤ) = ((d) ^ j) ^ (2 : ℤ) * (d) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K0 : (d) ^ ((2 * j + 1) : ℤ) = (((d) ^ j) ^ (2 : ℤ) * (d) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_3])
  have b1 : d * I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) * (d) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x1 x3; grind) | grind)
  have N1 : d * I.cos (e + f * x) ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x1) (zpow_ne_zero _ x3)
  have y1_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((-2 * j - 1) : ℤ) = ((I.cos (e + f * x)) ^ j) ^ (-2 : ℤ) * (I.cos (e + f * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have y1_3 : ((d) ^ (1 : ℤ)) ^ ((-2 * j - 1) : ℤ) = ((d) ^ j) ^ (-2 : ℤ) * (d) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K1 : (d * I.cos (e + f * x)) ^ ((-2 * j - 1) : ℤ) = (((I.cos (e + f * x)) ^ j) ^ (-2 : ℤ) * (I.cos (e + f * x)) ^ (-1 : ℤ)) * (((d) ^ j) ^ (-2 : ℤ) * (d) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-2 * j - 1) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_1, y1_3])
  have b2 : I.cos (e + f * x) ^ 2 = (I.cos (e + f * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x1 x3; grind) | grind)
  have N2 : I.cos (e + f * x) ^ 2 ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x1
  have y2_1 : ((I.cos (e + f * x)) ^ (2 : ℤ)) ^ ((-j) : ℤ) = ((I.cos (e + f * x)) ^ j) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K2 : (I.cos (e + f * x) ^ 2) ^ ((-j) : ℤ) = (((I.cos (e + f * x)) ^ j) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-j) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_1])
  have i0 : P.powDefined (d) (2 * ↑j + 1) := by
    have := L.pow.int_defined (d) ((2 * j + 1)) (by first | exact N0 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j + 1) : ℤ)) : 𝕜) = 2 * ↑j + 1 by push_cast; ring] at this
  have fi0 := L.alg.ne_zero _ _ i0
  have k0 : P.pow (d) (2 * ↑j + 1) = (d) ^ ((2 * j + 1) : ℤ) := by
    rw [show (2 * ↑j + 1 : 𝕜) = (((2 * j + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : d ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gz1 := L.alg.ne_zero _ _ z1
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [k0]
     try simp only [K0, K1, K2]
     have hX0 := zpow_ne_zero j x1
     generalize (I.cos (e + f * x)) ^ j = X0 at *
     have hX1 := zpow_ne_zero j x3
     generalize (d) ^ j = X1 at *
     generalize P.pow (d * I.cos (e + f * x)) (m) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q1 at *
     generalize P.pow (I.cos (e + f * x) ^ 2) ((m + -1) * 2⁻¹) = Q2 at *
     generalize hB1 : a + b * I.sin (e + f * x) ^ 2 = B1 at *
     generalize hB0 : d * I.cos (e + f * x) = B0 at *
     generalize hB2 : I.cos (e + f * x) ^ 2 = B2 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     first
       | done
       | ring1
       | (clear * - q0 cc0 cs0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 p0 p1 cc0 cs0 hB0 hB1 hB2 n1 n2 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [k0]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule25_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule25_offCut.conditions rule25_offCut.body rule25_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule25_offCut] at hc' hF
  simp only [rule25_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule25_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (varies_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rule25_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule25_offCut_v2fractional_complex : CRule.HoldsFX rule25_offCut.heads rule25_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule25_offCut.heads]) rule25_offCut_cut
    fun E => rule25_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule25_offCut]))

theorem rule28_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule28_offCut.conditions rule28_offCut.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule28_offCut.conditions F' rule28_offCut.result
      rule28_offCut.integrals rule28_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule28_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FnDeriv.tan L.fn (L.fn.tan_of _ c0) rfl
  have h1 : P.powDefined (I.tan (e + f * x)) ((2 * ↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.tan (e + f * x)) ((2 * ↑j0)) = (I.tan (e + f * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by rw [L.fn.tan_eq, h, zero_mul])
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (I.cos (e + f * x) ^ 2) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 j0 (((2 * ↑j0) + 1) * 2⁻¹) z1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have hb0 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬f = 0 := by first | assumption | grind
  have x0 : I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : I.ext.fn "ff" [e, f] ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.tan (e + f * x) = (I.sin (e + f * x)) ^ (1 : ℤ) * (I.cos (e + f * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N0 : I.tan (e + f * x) ≠ 0 := by rw [b0]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y0_0 : ((I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y0_1 : ((I.cos (e + f * x)) ^ (-1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.tan (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ)) * (((I.cos (e + f * x)) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_0, y0_1])
  have b1 : I.ext.fn "ff" [e, f] = (I.ext.fn "ff" [e, f]) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N1 : I.ext.fn "ff" [e, f] ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x3
  have y1_3 : ((I.ext.fn "ff" [e, f]) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = ((I.ext.fn "ff" [e, f]) ^ j0) ^ (2 : ℤ) * (I.ext.fn "ff" [e, f]) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K1 : (I.ext.fn "ff" [e, f]) ^ ((2 * j0 + 1) : ℤ) = (((I.ext.fn "ff" [e, f]) ^ j0) ^ (2 : ℤ) * (I.ext.fn "ff" [e, f]) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_3])
  have b2 : I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹ = (I.sin (e + f * x)) ^ (1 : ℤ) * (I.ext.fn "ff" [e, f]) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N2 : I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹ ≠ 0 := by rw [b2]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x3)
  have y2_0 : ((I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y2_3 : ((I.ext.fn "ff" [e, f]) ^ (-1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.ext.fn "ff" [e, f]) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K2 : (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ ((2 * j0) : ℤ) = (((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ)) * (((I.ext.fn "ff" [e, f]) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_0, y2_3])
  have b3 : I.cos (e + f * x) ^ 2 = (I.cos (e + f * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N3 : I.cos (e + f * x) ^ 2 ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x1
  have y3_1 : ((I.cos (e + f * x)) ^ (2 : ℤ)) ^ (j0 : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K3 : (I.cos (e + f * x) ^ 2) ^ (j0 : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_1])
  have i1 : P.powDefined (I.ext.fn "ff" [e, f]) ((2 * ↑j0) + 1) := by
    have := L.pow.int_defined (I.ext.fn "ff" [e, f]) ((2 * j0 + 1)) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + 1) : ℤ)) : 𝕜) = (2 * ↑j0) + 1 by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (I.ext.fn "ff" [e, f]) ((2 * ↑j0) + 1) = (I.ext.fn "ff" [e, f]) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0) + 1 : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have i2 : P.powDefined (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ((2 * ↑j0)) := by
    have := L.pow.int_defined (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ((2 * j0)) (by first | exact N2 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0) : ℤ)) : 𝕜) = (2 * ↑j0) by push_cast; ring] at this
  have fi2 := L.alg.ne_zero _ _ i2
  have k2 : P.pow (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ((2 * ↑j0)) = (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp only [L.fn.tan_eq, h, zero_mul, mul_zero])
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 n1 n2 zn1; grind)
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try simp only [k0, k1, k2]
     try simp only [zp1]
     try simp only [K0, K1, K2, K3]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (e + f * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x1
     generalize (I.cos (e + f * x)) ^ j0 = X1 at *
     have hX2 := zpow_ne_zero j0 x3
     generalize (I.ext.fn "ff" [e, f]) ^ j0 = X2 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q0 at *
     generalize hB1 : a + b * I.sin (e + f * x) ^ 2 = B1 at *
     generalize hB2 : I.cos (e + f * x) ^ 2 = B2 at *
     generalize hB0 : I.tan (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1]
     try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1 hB2
     field_simp
     try field_simp at hB0
     try field_simp at hB1
     try field_simp at hB2
     try simp only [zs1]
     first
       | done
       | ring1
       | (clear * - q0 cs0 cz0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 c0 s0 p0 cs0 cz0 hB0 hB1 hB2 zs1 n1 n2 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0]; try simp only [k0, k1, k2]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule28_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule28_offCut.conditions rule28_offCut.body rule28_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule28_offCut] at hc' hF
  simp only [rule28_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule28_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (varies_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rule28_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule28_offCut_v2fractional_complex : CRule.HoldsFX rule28_offCut.heads rule28_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule28_offCut.heads]) rule28_offCut_cut
    fun E => rule28_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule28_offCut]))

theorem rule29_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule29_offCut.conditions rule29_offCut.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))), ((.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "m"))]) :
    AntiderivSubstHoldsF I P "x" rule29_offCut.conditions F' rule29_offCut.result
      rule29_offCut.integrals rule29_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule29_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FnDeriv.tan L.fn (L.fn.tan_of _ c0) rfl
  have h1 : P.powDefined (d * I.tan (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) ((m + 1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  have z2 : P.powDefined (I.sin (e + f * x)) (m) := by assumption
  have zn2 := L.pow.ne_zero _ _ z2
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 1 (m + 1) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 1 (m + 1) z2 z2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have hb0 : I.ext.fn "ff" [e, f] * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) = I.sin (e + f * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb2 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬f = 0 := by first | assumption | grind
  have cc0 : d ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp only [L.fn.tan_eq, h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gz1 := L.alg.ne_zero _ _ z1
  have gz2 := L.alg.ne_zero _ _ z2
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1, hb2]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     generalize P.pow (d * I.tan (e + f * x)) (m) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q1 at *
     generalize P.pow (I.cos (e + f * x) ^ 2) ((m + 1) * 2⁻¹) = Q2 at *
     generalize P.pow (I.sin (e + f * x)) (m) = Q3 at *
     generalize hB1 : a + b * I.sin (e + f * x) ^ 2 = B1 at *
     generalize hB0 : d * I.tan (e + f * x) = B0 at *
     generalize hB2 : I.cos (e + f * x) ^ 2 = B2 at *
     generalize hB3 : I.sin (e + f * x) = B3 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1 hB2 hB3
     field_simp
     try field_simp at hB0
     try field_simp at hB1
     try field_simp at hB2
     try field_simp at hB3
     first
       | done
       | ring1
       | (clear * - q0 cc0 cs0 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 c0 p0 cc0 cs0 hB0 hB1 hB2 hB3 n1 n2 zn1 zn2; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule29_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule29_offCut.conditions rule29_offCut.body rule29_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule29_offCut] at hc' hF
  simp only [rule29_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule29_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (varies_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
        slope_values [rule29_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule29_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
        slope_values [rule29_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule29_offCut_v2fractional_complex : CRule.HoldsFX rule29_offCut.heads rule29_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule29_offCut.heads]) rule29_offCut_cut
    fun E => rule29_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule29_offCut]))

theorem rule33_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule33_offCut.conditions rule33_offCut.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule33_offCut.conditions F' rule33_offCut.result
      rule33_offCut.integrals rule33_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule33_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (I.cos (e + f * x)) ((2 * ↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.cos (e + f * x)) ((2 * ↑j0)) = (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (d * I.sin (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (I.cos (e + f * x) ^ 2) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (j0 - 1) (((2 * ↑j0) + -1) * 2⁻¹) z1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have hb0 : d * I.ext.fn "ff" [e, f] * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) = d * I.sin (e + f * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb2 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬f = 0 := by first | assumption | grind
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x1; grind) | grind)
  have N0 : I.cos (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
  have y0_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_1])
  have b1 : I.cos (e + f * x) ^ 2 = (I.cos (e + f * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x1; grind) | grind)
  have N1 : I.cos (e + f * x) ^ 2 ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x1
  have y1_1 : ((I.cos (e + f * x)) ^ (2 : ℤ)) ^ ((j0 - 1) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) * (I.cos (e + f * x)) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K1 : (I.cos (e + f * x) ^ 2) ^ ((j0 - 1) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) * (I.cos (e + f * x)) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_1])
  have cc0 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp only [h, zero_mul, mul_zero])
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 n1 n2 n3 zn1; grind)
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1, hb2]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try simp only [k0]
     try simp only [zp1]
     try simp only [K0, K1]
     have hX0 := zpow_ne_zero j0 x1
     generalize (I.cos (e + f * x)) ^ j0 = X0 at *
     generalize P.pow (d * I.sin (e + f * x)) (n) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q1 at *
     generalize hB2 : a + b * I.sin (e + f * x) ^ 2 = B2 at *
     generalize hB1 : d * I.sin (e + f * x) = B1 at *
     generalize hB3 : I.cos (e + f * x) ^ 2 = B3 at *
     generalize hB0 : I.cos (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1]
     field_simp
     try simp only [zs1]
     first
       | done
       | ring1
       | (clear * - q0 cc0 cs0 cz0 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 p0 cc0 cs0 cz0 hB0 hB1 hB2 hB3 zs1 n1 n2 n3 zn1; grind))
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

theorem rule33_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule33_offCut.conditions rule33_offCut.body rule33_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule33_offCut] at hc' hF
  simp only [rule33_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule33_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (varies_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rule33_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule33_offCut_v2fractional_complex : CRule.HoldsFX rule33_offCut.heads rule33_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule33_offCut.heads]) rule33_offCut_cut
    fun E => rule33_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule33_offCut]))

theorem rule34_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule34_offCut.conditions rule34_offCut.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))]) :
    AntiderivSubstHoldsF I P "x" rule34_offCut.conditions F' rule34_offCut.result
      rule34_offCut.integrals rule34_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule34_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  generalize I.ext.fn "k" [(m + -1) * P.pow 2 (-1)] = K at *
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (c * I.cos (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (d * I.sin (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) ((m + -1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-2 * j - 1) (2 * ((m + -1) * 2⁻¹ + -1 * ↑j)) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (-j) ((m + -1) * 2⁻¹ + -1 * ↑j) z1 z1 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have hb0 : d * I.ext.fn "ff" [e, f] * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) = d * I.sin (e + f * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb2 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬c = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : c ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : c = (c) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x1 x3; grind) | grind)
  have N0 : c ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x3
  have y0_3 : ((c) ^ (1 : ℤ)) ^ ((2 * j + 1) : ℤ) = ((c) ^ j) ^ (2 : ℤ) * (c) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K0 : (c) ^ ((2 * j + 1) : ℤ) = (((c) ^ j) ^ (2 : ℤ) * (c) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_3])
  have b1 : c * I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) * (c) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x1 x3; grind) | grind)
  have N1 : c * I.cos (e + f * x) ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x1) (zpow_ne_zero _ x3)
  have y1_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((-2 * j - 1) : ℤ) = ((I.cos (e + f * x)) ^ j) ^ (-2 : ℤ) * (I.cos (e + f * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have y1_3 : ((c) ^ (1 : ℤ)) ^ ((-2 * j - 1) : ℤ) = ((c) ^ j) ^ (-2 : ℤ) * (c) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K1 : (c * I.cos (e + f * x)) ^ ((-2 * j - 1) : ℤ) = (((I.cos (e + f * x)) ^ j) ^ (-2 : ℤ) * (I.cos (e + f * x)) ^ (-1 : ℤ)) * (((c) ^ j) ^ (-2 : ℤ) * (c) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-2 * j - 1) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_1, y1_3])
  have b2 : I.cos (e + f * x) ^ 2 = (I.cos (e + f * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x1 x3; grind) | grind)
  have N2 : I.cos (e + f * x) ^ 2 ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x1
  have y2_1 : ((I.cos (e + f * x)) ^ (2 : ℤ)) ^ ((-j) : ℤ) = ((I.cos (e + f * x)) ^ j) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K2 : (I.cos (e + f * x) ^ 2) ^ ((-j) : ℤ) = (((I.cos (e + f * x)) ^ j) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-j) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_1])
  have i0 : P.powDefined (c) (2 * ↑j + 1) := by
    have := L.pow.int_defined (c) ((2 * j + 1)) (by first | exact N0 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j + 1) : ℤ)) : 𝕜) = 2 * ↑j + 1 by push_cast; ring] at this
  have fi0 := L.alg.ne_zero _ _ i0
  have k0 : P.pow (c) (2 * ↑j + 1) = (c) ^ ((2 * j + 1) : ℤ) := by
    rw [show (2 * ↑j + 1 : 𝕜) = (((2 * j + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : c ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cc1 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
  have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have cs1 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp only [h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  have gz1 := L.alg.ne_zero _ _ z1
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1, hb2]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [k0]
     try simp only [K0, K1, K2]
     have hX0 := zpow_ne_zero j x1
     generalize (I.cos (e + f * x)) ^ j = X0 at *
     have hX1 := zpow_ne_zero j x3
     generalize (c) ^ j = X1 at *
     generalize P.pow (c * I.cos (e + f * x)) (m) = Q0 at *
     generalize P.pow (d * I.sin (e + f * x)) (n) = Q1 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q2 at *
     generalize P.pow (I.cos (e + f * x) ^ 2) ((m + -1) * 2⁻¹) = Q3 at *
     generalize hB2 : a + b * I.sin (e + f * x) ^ 2 = B2 at *
     generalize hB0 : c * I.cos (e + f * x) = B0 at *
     generalize hB1 : d * I.sin (e + f * x) = B1 at *
     generalize hB3 : I.cos (e + f * x) ^ 2 = B3 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     first
       | done
       | ring1
       | (clear * - q0 cc0 cc1 cs0 cs1 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 p0 p1 cc0 cc1 cs0 cs1 hB0 hB1 hB2 hB3 n1 n2 n3 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [k0]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rule34_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule34_offCut.conditions rule34_offCut.body rule34_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule34_offCut] at hc' hF
  simp only [rule34_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule34_offCut] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (varies_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rule34_offCut]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule34_offCut_v2fractional_complex : CRule.HoldsFX rule34_offCut.heads rule34_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule34_offCut.heads]) rule34_offCut_cut
    fun E => rule34_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule34_offCut]))

end OSR.Rubi.S4_1_7
