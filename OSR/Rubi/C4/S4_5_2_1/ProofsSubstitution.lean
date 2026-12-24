module

public import OSR.Rubi.C4.S4_5_2_1.StatedSubstitution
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

/-! # Rubi section 4.5.2.1: substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi.S4_5_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule33_source_nonzero_radicand_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) : ExcludedIsolatedF I P "x" rule33_source_nonzero_radicand.conditions rule33_source_nonzero_radicand.body
        [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))] ∧
      AntiderivSubstHoldsF I P "x" rule33_source_nonzero_radicand.conditions (away rule33_source_nonzero_radicand.body
        [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]) rule33_source_nonzero_radicand.result rule33_source_nonzero_radicand.integrals rule33_source_nonzero_radicand.substs := by
  refine ⟨L.isolated_of_zeros (w := (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
    (L.isolated_zeros _ (by rfl) fun env hc x hF => ?_) fun env hc x hF => ?_, L.slope_subst hM (L.bases_away _ _ _) _ _ (by rfl)
    (by rfl) (by decide) fun env hc x hN hz => ?_⟩
  · slope_values [rule33_source_nonzero_radicand] at hc hF ⊢
    have := L.fn.sq ((env "e") + (env "f") * x)
    grind
  · slope_values [rule33_source_nonzero_radicand] at hc hF ⊢
    have := L.fn.sq ((env "e") + (env "f") * x)
    first
      | grind
      | (refine ⟨by grind, fun h => ?_⟩
         have h2 := L.fn.csc_ne ((env "e") + (env "f") * x) (by grind)
         rw [L.fn.csc_eq] at h
         field_simp at h
         grind)
  · have hF := hN.self_of_nhds
    simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true] at hz
    slope_values [rule33_source_nonzero_radicand] at hc hF hz ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1 at *
    casesm* _ ∧ _
    have x0 := L.pow.ne_zero _ _ hz
    have q0 := L.fn.sq (e + f * x)
    have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
    have Dcsc0 := FnDeriv.csc L.fn (L.fn.csc_of _ s0) rfl
    have Dcot0 := FnDeriv.cot L.fn (L.fn.cot_of _ s0) rfl
    have hr1 : I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by assumption
    have n1 : a + b * I.fn .csc (e + f * x) ≠ 0 := by
      have := L.root_sq _ hr1
      first
        | assumption
        | grind
        | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
    have rs1 := L.root_sq _ hr1
    have rn1 := L.root_ne hr1 n1
    have h1 := L.root_pow _ 2⁻¹ hr1 n1
    have rp1 := L.pow_half _ n1
    have hr2 : I.rootDefined (c + d * I.fn .csc (e + f * x)) 2 := by assumption
    have n2 : c + d * I.fn .csc (e + f * x) ≠ 0 := by
      have := L.root_sq _ hr2
      first
        | assumption
        | grind
        | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
    have rs2 := L.root_sq _ hr2
    have rn2 := L.root_ne hr2 n2
    have h2 := L.root_pow _ 2⁻¹ hr2 n2
    have rp2 := L.pow_half _ n2
    have rq1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ^ 4 = (a + b * I.fn .csc (e + f * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs1]
    have rq2 : I.root (c + d * I.fn .csc (e + f * x)) 2 ^ 4 = (c + d * I.fn .csc (e + f * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs2]
    have u0 : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
      rw [L.fn.csc_eq, L.fn.cot_eq]; field_simp; grind
    have v0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
    have w0 : 1 + I.fn .cot (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
    have p0 : ¬b * c + -1 * a * d = 0 := by first | assumption | grind
    have rel1 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
    have p2 : ¬c ^ 2 + -1 * d ^ 2 = 0 := by first | assumption | grind
    have p3 : ¬a = 0 := by first | assumption | grind
    have p4 : ¬b = 0 := by first | assumption | grind
    have p5 : ¬f = 0 := by first | assumption | grind
    have p6 : ¬c = 0 := by first | assumption | grind
    have p7 : ¬d = 0 := by first | assumption | grind
    have cj : (I.fn .cot (e + f * x)) ^ 2 = -(a ^ 2)⁻¹ * ((a + b * I.fn .csc (e + f * x)) * (a + -1 * (b * I.fn .csc (e + f * x)))) := by
      have ha := L.fn.sq
      try simp only [L.fn.csc_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.tan_eq]
      field_simp
      grind
    have yy : (I.fn .cot (e + f * x) * (I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2)⁻¹) ^ 2 = -(a ^ 2)⁻¹ * (a + -1 * (b * I.fn .csc (e + f * x))) * (c + d * I.fn .csc (e + f * x))⁻¹ := by
      rw [mul_pow, cj, inv_pow]
      try rw [mul_pow]
      simp only [*]
      field_simp
    have yz : (I.fn .cot (e + f * x) * (I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2)⁻¹) ^ 4 = (-(a ^ 2)⁻¹ * (a + -1 * (b * I.fn .csc (e + f * x))) * (c + d * I.fn .csc (e + f * x))⁻¹) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, yy]
    have dd0 : ¬1 + a * c * (I.fn .cot (e + f * x) * (I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2)⁻¹) ^ 2 = 0 := by
      intro h0
      try simp only [yy, yz, rs1, rs2, rq1, rq2] at h0
      generalize hB0 : a + b * I.fn .csc (e + f * x) = B0 at *
      generalize hB1 : c + d * I.fn .csc (e + f * x) = B1 at *
      try field_simp at h0
      clear * - h0 u0 v0 w0 p0 rel1 p2 p3 p4 p5 p6 p7 cj n1 n2 hB0 hB1
      grind
    have ev0 : ∀ᶠ w in 𝓝 (I.fn .cot (e + f * x) * (I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2)⁻¹), 1 + a * c * w ^ 2 ≠ 0 :=
      (show ContinuousAt (fun w : 𝕜 => 1 + a * c * w ^ 2) _ by fun_prop).eventually_ne dd0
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
      generalize hD0 : 1 + a * c * (I.fn .cot (e + f * x) * (I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2)⁻¹) ^ 2 = D0 at *
      try simp only [yy, yz, rs1, rs2, rq1, rq2] at hD0
      generalize hB0 : a + b * I.fn .csc (e + f * x) = B0 at *
      generalize hB1 : c + d * I.fn .csc (e + f * x) = B1 at *
      try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, mul_pow, rs1, rs2, rq1, rq2]
      field_simp
      try field_simp at hD0
      try simp only [rs1, rs2, rq1, rq2]
      first
        | (clear * - u0 rel1 cj hD0 hB0 hB1; grind)
        | (clear * - u0 rel1 cj p3 p4 p5 p6 p7 hD0 hB0 hB1
           rcases (show b = a ∨ b = -a by grind) with rfl | rfl <;> (try field_simp at ⊢ hD0) <;> grind)
        | (clear * - u0 rel1 cj p3 p4 p5 p6 p7 hD0 hB0 hB1; grind)
        | (clear * - u0 v0 w0 p0 rel1 p2 p3 p4 p5 p6 p7 cj n1 n2 hB0 hB1 hD0 rs1 rs2; grind)
        | grind

theorem rule33_source_nonzero_radicand_v2fractional_real : CRule.HoldsFX rule33_source_nonzero_radicand.heads rule33_source_nonzero_radicand .real :=
  (holdsFX_excluded_subst ⟨rfl, rfl, rfl⟩ rule33_source_nonzero_radicand_substF).1 (by simp [Supported, rule33_source_nonzero_radicand.heads]) rfl

theorem rule33_source_nonzero_radicand_v2fractional_complex : CRule.HoldsFX rule33_source_nonzero_radicand.heads rule33_source_nonzero_radicand .complex :=
  (holdsFX_excluded_subst ⟨rfl, rfl, rfl⟩ rule33_source_nonzero_radicand_substF).2 (by simp [Supported, rule33_source_nonzero_radicand.heads]) rfl

end OSR.Rubi.S4_5_2_1
