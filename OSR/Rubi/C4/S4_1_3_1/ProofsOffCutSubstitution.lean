module

public import OSR.Rubi.C4.S4_1_3_1.StatedOffCutSubstitution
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

/-! # Rubi section 4.1.3.1: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi.S4_1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule45_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule45_offCut.conditions rule45_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule45_offCut.conditions F' rule45_offCut.result
      rule45_offCut.integrals rule45_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule45_offCut] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (A + B * I.sin (e + f * x)) (p) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (a + b * I.sin (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + b * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  have z2 : P.powDefined (c + d * I.sin (e + f * x)) 2⁻¹ := by assumption
  have zr2 : I.rootDefined (c + d * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have zn2 := L.pow.ne_zero _ _ z2
  have zs2 := L.root_sq _ zr2
  have ze2 := L.root_ne zr2 zn2
  have zp2 := L.pow_half _ zn2
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 1 (-1) (m + -1 * 2⁻¹) h1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 1 (-1) (n + -1 * 2⁻¹) h2 z2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have rel0 : b * c + a * d = 0 := by first | assumption | grind
  have rel1 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have p3 : ¬f = 0 := by first | assumption | grind
  have p4 : ¬d = 0 := by first | assumption | grind
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 rel0 rel1 n1 n2 n3; grind)
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [zp1, zp2]
     generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q0 at *
     generalize P.pow (c + d * I.sin (e + f * x)) (n) = Q1 at *
     generalize P.pow (A + B * I.sin (e + f * x)) (p) = Q2 at *
     generalize hB0 : a + b * I.sin (e + f * x) = B0 at *
     generalize hB1 : c + d * I.sin (e + f * x) = B1 at *
     generalize hB2 : A + B * I.sin (e + f * x) = B2 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - q0 rel0 rel1 cz0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 rel0 rel1 p2 p3 p4 cz0 hB0 hB1 hB2 zs1 zs2 n1 n2 n3; grind))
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

theorem rule45_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule45_offCut.conditions rule45_offCut.body rule45_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule45_offCut] at hc' hF
  simp only [rule45_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule45_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule45_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule45_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v => by
        slope_values [rule45_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule45_offCut_v2fractional_complex : CRule.HoldsFX rule45_offCut.heads rule45_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule45_offCut.heads]) rule45_offCut_cut
    fun E => rule45_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule45_offCut]))

theorem rule46_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule46_offCut.conditions rule46_offCut.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule46_offCut.conditions F' rule46_offCut.result
      rule46_offCut.integrals rule46_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule46_offCut] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (a + b * I.cos (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (c + d * I.cos (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (A + B * I.cos (e + f * x)) (p) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (a + b * I.cos (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + b * I.cos (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  have z2 : P.powDefined (c + d * I.cos (e + f * x)) 2⁻¹ := by assumption
  have zr2 : I.rootDefined (c + d * I.cos (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have zn2 := L.pow.ne_zero _ _ z2
  have zs2 := L.root_sq _ zr2
  have ze2 := L.root_ne zr2 zn2
  have zp2 := L.pow_half _ zn2
  obtain ⟨d0, e0⟩ := L.alg.combo L.pow 1 1 (-1) (m + -1 * 2⁻¹) h1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.combo L.pow 1 1 (-1) (n + -1 * 2⁻¹) h2 z2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have rel0 : b * c + a * d = 0 := by first | assumption | grind
  have rel1 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have p3 : ¬f = 0 := by first | assumption | grind
  have p4 : ¬d = 0 := by first | assumption | grind
  have cz0 : I.sin (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 rel0 rel1 n1 n2 n3; grind)
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [zp1, zp2]
     generalize P.pow (a + b * I.cos (e + f * x)) (m) = Q0 at *
     generalize P.pow (c + d * I.cos (e + f * x)) (n) = Q1 at *
     generalize P.pow (A + B * I.cos (e + f * x)) (p) = Q2 at *
     generalize hB0 : a + b * I.cos (e + f * x) = B0 at *
     generalize hB1 : c + d * I.cos (e + f * x) = B1 at *
     generalize hB2 : A + B * I.cos (e + f * x) = B2 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - q0 rel0 rel1 cz0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 rel0 rel1 p2 p3 p4 cz0 hB0 hB1 hB2 zs1 zs2 n1 n2 n3; grind))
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

theorem rule46_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule46_offCut.conditions rule46_offCut.body rule46_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule46_offCut] at hc' hF
  simp only [rule46_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule46_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rule46_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule46_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v => by
        slope_values [rule46_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule46_offCut_v2fractional_complex : CRule.HoldsFX rule46_offCut.heads rule46_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule46_offCut.heads]) rule46_offCut_cut
    fun E => rule46_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule46_offCut]))

end OSR.Rubi.S4_1_3_1
