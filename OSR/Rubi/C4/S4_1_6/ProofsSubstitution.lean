module

public import OSR.Rubi.C4.S4_1_6.Stated
public import OSR.Rubi.C4.S4_1_6.StatedSubstitution
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantSubstitution
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionOpenMap

@[expose] public section

/-! # Rubi section 4.1.6: substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi.S4_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule6_nonzero_radicand_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) : ExcludedIsolatedF I P "x" rule6_nonzero_radicand.conditions rule6_nonzero_radicand.body
        [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))] ∧
      AntiderivSubstHoldsF I P "x" rule6_nonzero_radicand.conditions (away rule6_nonzero_radicand.body
        [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]) rule6_nonzero_radicand.result rule6_nonzero_radicand.integrals rule6_nonzero_radicand.substs := by
  refine ⟨L.isolated_zeros _ (by rfl) fun env hc x hF => ?_, L.slope_subst hM (L.bases_away _ _ _) _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rule6_nonzero_radicand] at hc hF ⊢
    have := L.fn.sq ((env "d") + (env "e") * x)
    grind
  · have hF := hN.self_of_nhds
    simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true] at hz
    slope_values [rule6_nonzero_radicand] at hc hF hz ⊢
    generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    casesm* _ ∧ _
    have x0 := L.pow.ne_zero _ _ hz
    have q0 := L.fn.sq (d + e * x)
    have hr1 : I.rootDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 := by assumption
    have n1 : a + b * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := by
      have := L.root_sq _ hr1
      first
        | assumption
        | grind
        | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
    have rs1 := L.root_sq _ hr1
    have rn1 := L.root_ne hr1 n1
    have h1 := L.root_pow _ 2⁻¹ hr1 n1
    have rp1 := L.pow_half _ n1
    have hb0 : a + (b * I.cos (d + e * x) + c * I.sin (d + e * x)) = a + b * I.cos (d + e * x) + c * I.sin (d + e * x) := by
      first
        | (field_simp; done)
        | (field_simp; ring1)
        | ring1
        | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
    have rel0 : b ^ 2 + c ^ 2 = 0 := by first | assumption | grind
    have p1 : ¬a = 0 := by first | assumption | grind
    have p2 : ¬b = 0 := by first | assumption | grind
    have p3 : ¬e = 0 := by first | assumption | grind
    have p4 : ¬c = 0 := by first | assumption | grind
    all_goals try constructorm* _ ∧ _
    all_goals try simp only [hb0]
    all_goals try
      (refine Eq.trans ?_ (Eq.refl _)
       try simp only [rp1]
       generalize hB0 : a + b * I.cos (d + e * x) + c * I.sin (d + e * x) = B0 at *
       try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, rs1]
       field_simp
       try simp only [rs1]
       first
         | done
         | ring1
         | (clear * - q0 rel0 hB0; grind)
         | grind
         | (clear * - q0 rel0 p1 p2 p3 p4 hB0 rs1 n1; grind))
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


theorem rule6_nonzero_radicand_v2fractional_complex : CRule.HoldsFX rule6_nonzero_radicand.heads rule6_nonzero_radicand .complex :=
  (holdsFX_excluded_subst ⟨rfl, rfl, rfl⟩ rule6_nonzero_radicand_substF).2 (by simp [Supported, rule6_nonzero_radicand.heads]) rfl

theorem rule16_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) : AntiderivSubstHoldsF I P "x" rule16.conditions rule16.body rule16.result
      rule16.integrals rule16.substs := by
  refine L.slope_subst hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rule16] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (d + e * x)
  have hr1 : I.rootDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) 2 := by assumption
  have n1 : a + b * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := by
    have := L.root_sq _ hr1
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have hb0 : a + (b * I.cos (d + e * x) + c * I.sin (d + e * x)) = a + b * I.cos (d + e * x) + c * I.sin (d + e * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have rel0 : b ^ 2 + c ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬a = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have p3 : ¬e = 0 := by first | assumption | grind
  have p4 : ¬c = 0 := by first | assumption | grind
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [rp1]
     generalize hB0 : a + b * I.cos (d + e * x) + c * I.sin (d + e * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, rs1]
     field_simp
     try simp only [rs1]
     first
       | done
       | ring1
       | (clear * - q0 rel0 hB0; grind)
       | grind
       | (clear * - q0 rel0 p1 p2 p3 p4 hB0 rs1 n1; grind))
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

theorem rule16_fractional_complex : CRule.HoldsF rule16 .complex :=
  rule16_substF Laws.complex openMaps_complex

end OSR.Rubi.S4_1_6
