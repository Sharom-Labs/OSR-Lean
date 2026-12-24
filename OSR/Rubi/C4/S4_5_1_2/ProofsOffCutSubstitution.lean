module

public import OSR.Rubi.C4.S4_5_1_2.StatedOffCutSubstitution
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

/-! # Rubi section 4.5.1.2: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi.S4_5_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule20_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule20_offCut.conditions rule20_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule20_offCut.conditions F' rule20_offCut.result
      rule20_offCut.integrals rule20_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule20_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have Dcot0 := FnDeriv.cot L.fn (L.fn.cot_of _ s0) rfl
  have hr1 : I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by assumption
  have n1 : a + b * I.fn .csc (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by assumption : P.powDefined (a + b * I.fn .csc (e + f * x)) 2⁻¹)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have h2 : P.powDefined (d * I.fn .csc (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (a + -1 * b * I.fn .csc (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + -1 * b * I.fn .csc (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 0 (-1) (n + -1) h2 h2 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have u0 : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]; field_simp; grind
  have v0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have w0 : 1 + I.fn .cot (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬b = 0 := by first | assumption | grind
  have p2 : ¬f = 0 := by first | assumption | grind
  have cc0 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try simp only [rp1, zp1]
     generalize P.pow (d * I.fn .csc (e + f * x)) (n) = Q0 at *
     generalize hB2 : a + -1 * b * I.fn .csc (e + f * x) = B2 at *
     generalize hB0 : a + b * I.fn .csc (e + f * x) = B0 at *
     generalize hB1 : d * I.fn .csc (e + f * x) = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, rs1, zs1]
     field_simp
     try simp only [rs1, zs1]
     first
       | done
       | ring1
       | (clear * - u0 rel0 cc0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - u0 v0 w0 rel0 p1 p2 cc0 hB0 hB1 hB2 rs1 zs1 n1 n2 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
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
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule20_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule20_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule20_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule20_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule20_offCut_v2fractional_complex : CRule.HoldsFX rule20_offCut.heads rule20_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule20_offCut.heads]) rule20_offCut_cut
    fun E => rule20_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule20_offCut]))

theorem rule41_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule41_offCut.conditions rule41_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule41_offCut.conditions F' rule41_offCut.result
      rule41_offCut.integrals rule41_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule41_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have Dcot0 := FnDeriv.cot L.fn (L.fn.cot_of _ s0) rfl
  have h1 : P.powDefined (a + b * I.fn .csc (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (d * I.fn .csc (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (a + b * I.fn .csc (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  have z2 : P.powDefined (a + -1 * b * I.fn .csc (e + f * x)) 2⁻¹ := by assumption
  have zr2 : I.rootDefined (a + -1 * b * I.fn .csc (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have zn2 := L.pow.ne_zero _ _ z2
  have zs2 := L.root_sq _ zr2
  have ze2 := L.root_ne zr2 zn2
  have zp2 := L.pow_half _ zn2
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 1 (-1) (m + -1 * 2⁻¹) h1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 0 (-1) (n + -1) h2 h2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have u0 : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]; field_simp; grind
  have v0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have w0 : 1 + I.fn .cot (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬b = 0 := by first | assumption | grind
  have p2 : ¬f = 0 := by first | assumption | grind
  have cc0 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [zp1, zp2]
     generalize P.pow (a + b * I.fn .csc (e + f * x)) (m) = Q0 at *
     generalize P.pow (d * I.fn .csc (e + f * x)) (n) = Q1 at *
     generalize hB2 : a + -1 * b * I.fn .csc (e + f * x) = B2 at *
     generalize hB0 : a + b * I.fn .csc (e + f * x) = B0 at *
     generalize hB1 : d * I.fn .csc (e + f * x) = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - u0 rel0 cc0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - u0 v0 w0 rel0 p1 p2 cc0 hB0 hB1 hB2 zs1 zs2 n1 n2 zn2; grind))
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

theorem rule41_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule41_offCut.conditions rule41_offCut.body rule41_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule41_offCut] at hc' hF
  simp only [rule41_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule41_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule41_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule41_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule41_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule41_offCut_v2fractional_complex : CRule.HoldsFX rule41_offCut.heads rule41_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule41_offCut.heads]) rule41_offCut_cut
    fun E => rule41_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule41_offCut]))

theorem rule49_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule49_offCut.conditions rule49_offCut.body F'
      [((.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule49_offCut.conditions F' rule49_offCut.result
      rule49_offCut.integrals rule49_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule49_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
  have Dcot0 := FnDeriv.cot L.fn (L.fn.cot_of _ s0) rfl
  have h1 : P.powDefined (a + b * I.fn .csc (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have z1 : P.powDefined (1 + I.fn .csc (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (1 + I.fn .csc (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  have z2 : P.powDefined (1 + -1 * I.fn .csc (e + f * x)) 2⁻¹ := by assumption
  have zr2 : I.rootDefined (1 + -1 * I.fn .csc (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have zn2 := L.pow.ne_zero _ _ z2
  have zs2 := L.root_sq _ zr2
  have ze2 := L.root_ne zr2 zn2
  have zp2 := L.pow_half _ zn2
  have u0 : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]; field_simp; grind
  have v0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have w0 : 1 + I.fn .cot (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have p0 : ¬f = 0 := by first | assumption | grind
  have gh1 := L.alg.ne_zero _ _ h1
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [zp1, zp2]
     generalize P.pow (a + b * I.fn .csc (e + f * x)) (m) = Q0 at *
     generalize hB2 : 1 + -1 * I.fn .csc (e + f * x) = B2 at *
     generalize hB0 : a + b * I.fn .csc (e + f * x) = B0 at *
     generalize hB1 : 1 + I.fn .csc (e + f * x) = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - u0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - u0 v0 w0 p0 hB0 hB1 hB2 zs1 zs2 n1 zn1 zn2; grind))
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

theorem rule49_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule49_offCut.conditions rule49_offCut.body rule49_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule49_offCut] at hc' hF
  simp only [rule49_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule49_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((varies_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_add (1)).congr fun v => by
        slope_values [rule49_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule49_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := -1) (by grind)).const_add (1)).congr fun v => by
        slope_values [rule49_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule49_offCut_v2fractional_complex : CRule.HoldsFX rule49_offCut.heads rule49_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule49_offCut.heads]) rule49_offCut_cut
    fun E => rule49_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule49_offCut]))

end OSR.Rubi.S4_5_1_2
