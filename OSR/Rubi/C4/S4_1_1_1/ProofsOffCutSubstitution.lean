module

public import OSR.Rubi.C4.S4_1_1_1.StatedOffCutSubstitution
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

/-! # Rubi section 4.1.1.1: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi.S4_1_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule35_offCut_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {F' : Expr} (hB : Bases I P rule35_offCut.conditions rule35_offCut.body F'
      [((.app2 .add (.int 1) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivSubstHoldsF I P "x" rule35_offCut.conditions F' rule35_offCut.result
      rule35_offCut.integrals rule35_offCut.substs := by
  refine L.slope_subst hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rule35_offCut] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (c + d * x)
  have h1 : P.powDefined (a + b * I.sin (c + d * x)) (n) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have z1 : P.powDefined (1 + I.sin (c + d * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (1 + I.sin (c + d * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne zr1 zn1
  have zp1 := L.pow_half _ zn1
  have z2 : P.powDefined (1 + -1 * I.sin (c + d * x)) 2⁻¹ := by assumption
  have zr2 : I.rootDefined (1 + -1 * I.sin (c + d * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have zn2 := L.pow.ne_zero _ _ z2
  have zs2 := L.root_sq _ zr2
  have ze2 := L.root_ne zr2 zn2
  have zp2 := L.pow_half _ zn2
  have p0 : ¬d = 0 := by first | assumption | grind
  have gh1 := L.alg.ne_zero _ _ h1
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [zp1, zp2]
     generalize P.pow (a + b * I.sin (c + d * x)) (n) = Q0 at *
     generalize hB2 : 1 + -1 * I.sin (c + d * x) = B2 at *
     generalize hB0 : a + b * I.sin (c + d * x) = B0 at *
     generalize hB1 : 1 + I.sin (c + d * x) = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - q0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 p0 hB0 hB1 hB2 zs1 zs2 n1 zn1 zn2; grind))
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

theorem rule35_offCut_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule35_offCut.conditions rule35_offCut.body rule35_offCut.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := Laws.complexWith E
  slope_values [rule35_offCut] at hc' hF
  simp only [rule35_offCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule35_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((varies_sine (E := E) (t := t) (a := (env "c")) (b := (env "d")) (by simp_all)).const_add (1)).congr fun v => by
        slope_values [rule35_offCut]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rule35_offCut] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((varies_sine (E := E) (t := t) (a := (env "c")) (b := (env "d")) (by simp_all)).const_mul (c := -1) (by grind)).const_add (1)).congr fun v => by
        slope_values [rule35_offCut]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule35_offCut_v2fractional_complex : CRule.HoldsFX rule35_offCut.heads rule35_offCut .complex :=
  holdsFX_bases_subst ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule35_offCut.heads]) rule35_offCut_cut
    fun E => rule35_offCut_substF (Laws.complexWith E) openMaps_complex
      (bases_complex E _ _ _ _ _ (by simp [rule35_offCut]))

end OSR.Rubi.S4_1_1_1
