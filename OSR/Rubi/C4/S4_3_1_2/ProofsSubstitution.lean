module

public import OSR.Rubi.C4.S4_3_1_2.Proofs1
public import OSR.Rubi.C4.S4_3_1_2.Stated
public import OSR.Rubi.C4.S4_3_1_2.StatedSubstitution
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

/-! # Rubi section 4.3.1.2: substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi.S4_3_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule4_source_nondegenerate_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) : AntiderivSubstHoldsF I P "x" rule4_source_nondegenerate.conditions rule4_source_nondegenerate.body rule4_source_nondegenerate.result
      rule4_source_nondegenerate.integrals rule4_source_nondegenerate.substs := by
  refine L.slope_subst hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rule4_source_nondegenerate] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1 at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have Dtan0 := FnDeriv.tan L.fn (L.fn.tan_of _ c0) rfl
  have hr1 : I.rootDefined (a + b * I.tan (e + f * x)) 2 := by assumption
  have n1 : a + b * I.tan (e + f * x) ≠ 0 := by
    have := L.root_sq _ hr1
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have rq1 : I.root (a + b * I.tan (e + f * x)) 2 ^ 4 = (a + b * I.tan (e + f * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs1]
  have u0 : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; grind
  have v0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have w0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have rel0 : a ^ 2 + b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬a = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have p3 : ¬f = 0 := by first | assumption | grind
  have cj : (I.fn .sec (e + f * x)) ^ 2 = (a ^ 2)⁻¹ * ((a + b * I.tan (e + f * x)) * (a + -1 * (b * I.tan (e + f * x)))) := by
    have ha := L.fn.sq
    try simp only [L.fn.csc_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.tan_eq]
    field_simp
    grind
  have yy : (I.fn .sec (e + f * x) * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹) ^ 2 = (a ^ 2)⁻¹ * (a + -1 * (b * I.tan (e + f * x))) := by
    rw [mul_pow, cj, inv_pow]
    try rw [mul_pow]
    simp only [*]
    field_simp
  have yz : (I.fn .sec (e + f * x) * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹) ^ 4 = ((a ^ 2)⁻¹ * (a + -1 * (b * I.tan (e + f * x)))) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, yy]
  have dd0 : ¬2 + -1 * a * (I.fn .sec (e + f * x) * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹) ^ 2 = 0 := by
    intro h0
    try simp only [yy, yz, rs1, rq1] at h0
    generalize hB0 : a + b * I.tan (e + f * x) = B0 at *
    try field_simp at h0
    clear * - h0 u0 v0 w0 rel0 p1 p2 p3 cj n1 hB0
    grind
  have ev0 : ∀ᶠ w in 𝓝 (I.fn .sec (e + f * x) * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹), 2 + -1 * a * w ^ 2 ≠ 0 :=
    (show ContinuousAt (fun w : 𝕜 => 2 + -1 * a * w ^ 2) _ by fun_prop).eventually_ne dd0
  all_goals try constructorm* _ ∧ _
  all_goals try first
    | assumption
    | trivial
    | exact mul_ne_zero (by assumption) (by assumption)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try
    (refine .inr (.inr ?_)
     filter_upwards [ev0] with w hev0
     first | assumption | grind)
  all_goals try
    (refine .inl ?_
     simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]
     grind)
  all_goals
    refine Eq.trans ?_ (Eq.refl _)
    generalize hD0 : 2 + -1 * a * (I.fn .sec (e + f * x) * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹) ^ 2 = D0 at *
    try simp only [yy, yz, rs1, rq1] at hD0
    generalize hB0 : a + b * I.tan (e + f * x) = B0 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, mul_pow, rs1, rq1]
    field_simp
    try field_simp at hD0
    try simp only [rs1, rq1]
    first
      | (clear * - u0 rel0 cj hD0 hB0; grind)
      | (clear * - u0 rel0 cj p1 p2 p3 hD0 hB0; grind)
      | (clear * - u0 v0 w0 rel0 p1 p2 p3 cj n1 hB0 hD0 rs1; grind)
      | grind

theorem rule4_source_nondegenerate_fractional_complex : CRule.HoldsF rule4_source_nondegenerate .complex :=
  rule4_source_nondegenerate_substF Laws.complex openMaps_complex

theorem rule10_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) : AntiderivSubstHoldsF I P "x" rule10.conditions rule10.body rule10.result
      rule10.integrals rule10.substs := by
  refine L.slope_subst hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rule10] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have Dtan0 := FnDeriv.tan L.fn (L.fn.tan_of _ c0) rfl
  have hr1 : I.rootDefined (d * I.fn .sec (e + f * x)) 2 := by assumption
  have n1 : d * I.fn .sec (e + f * x) ≠ 0 := by
    have := L.root_sq _ hr1
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have hr2 : I.rootDefined (a + b * I.tan (e + f * x)) 2 := by assumption
  have n2 : a + b * I.tan (e + f * x) ≠ 0 := by
    have := L.root_sq _ hr2
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs2 := L.root_sq _ hr2
  have rn2 := L.root_ne hr2 n2
  have h2 := L.root_pow _ 2⁻¹ hr2 n2
  have rp2 := L.pow_half _ n2
  have rq1 : I.root (d * I.fn .sec (e + f * x)) 2 ^ 4 = (d * I.fn .sec (e + f * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs1]
  have rq2 : I.root (a + b * I.tan (e + f * x)) 2 ^ 4 = (a + b * I.tan (e + f * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs2]
  have u0 : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; grind
  have v0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have w0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have rel0 : a ^ 2 + b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬d = 0 := by first | assumption | grind
  have p2 : ¬f = 0 := by first | assumption | grind
  have p3 : ¬a = 0 := by first | assumption | grind
  have p4 : ¬b = 0 := by first | assumption | grind
  have yy : (I.root (a + b * I.tan (e + f * x)) 2 * (I.root (d * I.fn .sec (e + f * x)) 2)⁻¹) ^ 2 = (a + b * I.tan (e + f * x)) * (d * I.fn .sec (e + f * x))⁻¹ := by
    simp only [mul_pow, inv_pow, mul_inv, rs1, rs2]
    try ring
  have yz : (I.root (a + b * I.tan (e + f * x)) 2 * (I.root (d * I.fn .sec (e + f * x)) 2)⁻¹) ^ 4 = ((a + b * I.tan (e + f * x)) * (d * I.fn .sec (e + f * x))⁻¹) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, yy]
  have dd0 : ¬a ^ 2 + d ^ 2 * (I.root (a + b * I.tan (e + f * x)) 2 * (I.root (d * I.fn .sec (e + f * x)) 2)⁻¹) ^ 4 = 0 := by
    intro h0
    try simp only [yy, yz, rs1, rs2, rq1, rq2] at h0
    generalize hB0 : d * I.fn .sec (e + f * x) = B0 at *
    generalize hB1 : a + b * I.tan (e + f * x) = B1 at *
    try field_simp at h0
    clear * - h0 u0 v0 w0 rel0 p1 p2 p3 p4 n1 n2 hB0 hB1
    grind
  have ev0 : ∀ᶠ w in 𝓝 (I.root (a + b * I.tan (e + f * x)) 2 * (I.root (d * I.fn .sec (e + f * x)) 2)⁻¹), a ^ 2 + d ^ 2 * w ^ 4 ≠ 0 :=
    (show ContinuousAt (fun w : 𝕜 => a ^ 2 + d ^ 2 * w ^ 4) _ by fun_prop).eventually_ne dd0
  all_goals try constructorm* _ ∧ _
  all_goals try first
    | assumption
    | trivial
    | exact mul_ne_zero (by assumption) (by assumption)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try
    (refine .inr (.inr ?_)
     filter_upwards [ev0] with w hev0
     first | assumption | grind)
  all_goals try
    (refine .inl ?_
     simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]
     grind)
  all_goals
    refine Eq.trans ?_ (Eq.refl _)
    generalize hD0 : a ^ 2 + d ^ 2 * (I.root (a + b * I.tan (e + f * x)) 2 * (I.root (d * I.fn .sec (e + f * x)) 2)⁻¹) ^ 4 = D0 at *
    try simp only [yy, yz, rs1, rs2, rq1, rq2] at hD0
    generalize hB0 : d * I.fn .sec (e + f * x) = B0 at *
    generalize hB1 : a + b * I.tan (e + f * x) = B1 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, mul_pow, rs1, rs2, rq1, rq2]
    field_simp
    try field_simp at hD0
    try simp only [rs1, rs2, rq1, rq2]
    first
      | (clear * - u0 rel0 hD0 hB0 hB1; grind)
      | (clear * - u0 rel0 p1 p2 p3 p4 hD0 hB0 hB1; grind)
      | (clear * - u0 v0 w0 rel0 p1 p2 p3 p4 n1 n2 hB0 hB1 hD0 rs1 rs2; grind)
      | grind

theorem rule10_fractional_complex : CRule.HoldsF rule10 .complex :=
  rule10_substF Laws.complex openMaps_complex

theorem rule24_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) : AntiderivSubstHoldsF I P "x" rule24.conditions rule24.body rule24.result
      rule24.integrals rule24.substs := by
  refine L.slope_subst hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rule24] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FnDeriv.sec L.fn (L.fn.sec_of _ c0) rfl
  have Dtan0 := FnDeriv.tan L.fn (L.fn.tan_of _ c0) rfl
  have u0 : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; grind
  have v0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have w0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have p0 : ¬a ^ 2 + b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬a = 0 := by first | assumption | grind
  have p3 : ¬b = 0 := by first | assumption | grind
  have m0 : a + b * I.tan (e + f * x) ≠ 0 := by grind
  have dd0 : ¬a ^ 2 + b ^ 2 + -1 * ((b + -1 * a * I.tan (e + f * x)) * (I.fn .sec (e + f * x))⁻¹) ^ 2 = 0 := by
    intro h0
    generalize hB0 : a + b * I.tan (e + f * x) = B0 at *
    try field_simp at h0
    clear * - h0 u0 v0 w0 p0 p1 p2 p3 m0 hB0
    grind
  have ev0 : ∀ᶠ w in 𝓝 ((b + -1 * a * I.tan (e + f * x)) * (I.fn .sec (e + f * x))⁻¹), a ^ 2 + b ^ 2 + -1 * w ^ 2 ≠ 0 :=
    (show ContinuousAt (fun w : 𝕜 => a ^ 2 + b ^ 2 + -1 * w ^ 2) _ by fun_prop).eventually_ne dd0
  all_goals try constructorm* _ ∧ _
  all_goals try first
    | assumption
    | trivial
    | exact mul_ne_zero (by assumption) (by assumption)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try
    (refine .inr (.inr ?_)
     filter_upwards [ev0] with w hev0
     first | assumption | grind)
  all_goals try
    (refine .inl ?_
     simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]
     grind)
  all_goals
    refine Eq.trans ?_ (Eq.refl _)
    generalize hD0 : a ^ 2 + b ^ 2 + -1 * ((b + -1 * a * I.tan (e + f * x)) * (I.fn .sec (e + f * x))⁻¹) ^ 2 = D0 at *
    generalize hB0 : a + b * I.tan (e + f * x) = B0 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, mul_pow]
    field_simp
    try field_simp at hD0
    first
      | (clear * - u0 hD0 hB0; grind)
      | (clear * - u0 p1 p2 p3 hD0 hB0; grind)
      | (clear * - u0 v0 w0 p0 p1 p2 p3 m0 hB0 hD0 ; grind)
      | grind

theorem rule24_fractional_complex : CRule.HoldsF rule24 .complex :=
  rule24_substF Laws.complex openMaps_complex

theorem rule32_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) : AntiderivSubstHoldsF I P "x" rule32.conditions rule32.body rule32.result
      rule32.integrals rule32.substs := by
  refine L.slope_subst hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rule32] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FnDeriv.tan L.fn (L.fn.tan_of _ c0) rfl
  have hr1 : I.rootDefined (a + b * I.tan (e + f * x)) 2 := by assumption
  have n1 : a + b * I.tan (e + f * x) ≠ 0 := by
    have := L.root_sq _ hr1
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have hr2 : I.rootDefined (d * I.cos (e + f * x)) 2 := by assumption
  have n2 : d * I.cos (e + f * x) ≠ 0 := by
    have := L.root_sq _ hr2
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs2 := L.root_sq _ hr2
  have rn2 := L.root_ne hr2 n2
  have h2 := L.root_pow _ 2⁻¹ hr2 n2
  have rp2 := L.pow_half _ n2
  have rq1 : I.root (a + b * I.tan (e + f * x)) 2 ^ 4 = (a + b * I.tan (e + f * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs1]
  have rq2 : I.root (d * I.cos (e + f * x)) 2 ^ 4 = (d * I.cos (e + f * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs2]
  have rel0 : a ^ 2 + b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬a = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have p3 : ¬f = 0 := by first | assumption | grind
  have p4 : ¬d = 0 := by first | assumption | grind
  have yy : (I.root (d * I.cos (e + f * x)) 2 * I.root (a + b * I.tan (e + f * x)) 2) ^ 2 = (d * I.cos (e + f * x)) * (a + b * I.tan (e + f * x)) := by
    simp only [mul_pow, inv_pow, mul_inv, rs1, rs2]
    try ring
  have yz : (I.root (d * I.cos (e + f * x)) 2 * I.root (a + b * I.tan (e + f * x)) 2) ^ 4 = ((d * I.cos (e + f * x)) * (a + b * I.tan (e + f * x))) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, yy]
  have dd0 : ¬a ^ 2 * d ^ 2 + (I.root (d * I.cos (e + f * x)) 2 * I.root (a + b * I.tan (e + f * x)) 2) ^ 4 = 0 := by
    intro h0
    try simp only [yy, yz, rs1, rs2, rq1, rq2] at h0
    generalize hB0 : a + b * I.tan (e + f * x) = B0 at *
    generalize hB1 : d * I.cos (e + f * x) = B1 at *
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0 hB0 hB1
    try field_simp at h0
    try field_simp at hB0
    try field_simp at hB1
    clear * - h0 q0 c0 rel0 p1 p2 p3 p4 n1 n2 hB0 hB1
    grind
  have ev0 : ∀ᶠ w in 𝓝 (I.root (d * I.cos (e + f * x)) 2 * I.root (a + b * I.tan (e + f * x)) 2), a ^ 2 * d ^ 2 + w ^ 4 ≠ 0 :=
    (show ContinuousAt (fun w : 𝕜 => a ^ 2 * d ^ 2 + w ^ 4) _ by fun_prop).eventually_ne dd0
  all_goals try constructorm* _ ∧ _
  all_goals try first
    | assumption
    | trivial
    | exact mul_ne_zero (by assumption) (by assumption)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try
    (refine .inr (.inr ?_)
     filter_upwards [ev0] with w hev0
     first | assumption | grind)
  all_goals try
    (refine .inl ?_
     simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]
     grind)
  all_goals
    refine Eq.trans ?_ (Eq.refl _)
    generalize hD0 : a ^ 2 * d ^ 2 + (I.root (d * I.cos (e + f * x)) 2 * I.root (a + b * I.tan (e + f * x)) 2) ^ 4 = D0 at *
    try simp only [yy, yz, rs1, rs2, rq1, rq2] at hD0
    generalize hB0 : a + b * I.tan (e + f * x) = B0 at *
    generalize hB1 : d * I.cos (e + f * x) = B1 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, mul_pow, rs1, rs2, rq1, rq2]
    try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hD0 hB0 hB1
    field_simp
    try field_simp at hD0
    try field_simp at hB0
    try field_simp at hB1
    try simp only [rs1, rs2, rq1, rq2]
    first
      | (clear * - q0 rel0 hD0 hB0 hB1; grind)
      | (clear * - q0 rel0 p1 p2 p3 p4 hD0 hB0 hB1; grind)
      | (clear * - q0 c0 rel0 p1 p2 p3 p4 n1 n2 hB0 hB1 hD0 rs1 rs2; grind)
      | grind

theorem rule32_fractional_complex : CRule.HoldsF rule32 .complex :=
  rule32_substF Laws.complex openMaps_complex

end OSR.Rubi.S4_3_1_2
