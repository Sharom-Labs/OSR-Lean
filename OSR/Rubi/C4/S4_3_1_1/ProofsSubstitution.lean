module

public import OSR.Rubi.C4.S4_3_1_1.Stated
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

/-! # Rubi section 4.3.1.1: substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi.S4_3_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule10_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) : AntiderivSubstHoldsF I P "x" rule10.conditions rule10.body rule10.result
      rule10.integrals rule10.substs := by
  refine L.slope_subst hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rule10] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (c + d * x)
  have c0 : I.cos (c + d * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (c + d * x))
  have Dtan0 := FnDeriv.tan L.fn (L.fn.tan_of _ c0) rfl
  have hr1 : I.rootDefined (a + b * I.tan (c + d * x)) 2 := by assumption
  have n1 : a + b * I.tan (c + d * x) ≠ 0 := by
    have := L.root_sq _ hr1
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have rq1 : I.root (a + b * I.tan (c + d * x)) 2 ^ 4 = (a + b * I.tan (c + d * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs1]
  have u0 : I.fn .sec (c + d * x) ^ 2 = 1 + I.tan (c + d * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; grind
  have v0 : I.fn .sec (c + d * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have w0 : 1 + I.tan (c + d * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have rel0 : a ^ 2 + b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬a = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have p3 : ¬d = 0 := by first | assumption | grind
  have dd0 : ¬2 * a + -1 * I.root (a + b * I.tan (c + d * x)) 2 ^ 2 = 0 := by
    intro h0
    try simp only [rs1, rq1] at h0
    generalize hB0 : a + b * I.tan (c + d * x) = B0 at *
    try field_simp at h0
    clear * - h0 u0 v0 w0 rel0 p1 p2 p3 n1 hB0
    grind
  have ev0 : ∀ᶠ w in 𝓝 (I.root (a + b * I.tan (c + d * x)) 2), 2 * a + -1 * w ^ 2 ≠ 0 :=
    (show ContinuousAt (fun w : 𝕜 => 2 * a + -1 * w ^ 2) _ by fun_prop).eventually_ne dd0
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
    generalize hD0 : 2 * a + -1 * I.root (a + b * I.tan (c + d * x)) 2 ^ 2 = D0 at *
    try simp only [rs1, rq1] at hD0
    generalize hB0 : a + b * I.tan (c + d * x) = B0 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, mul_pow, rs1, rq1]
    field_simp
    try field_simp at hD0
    try simp only [rs1, rq1]
    first
      | (clear * - u0 rel0 hD0 hB0; grind)
      | (clear * - u0 rel0 p1 p2 p3 hD0 hB0; grind)
      | (clear * - u0 v0 w0 rel0 p1 p2 p3 n1 hB0 hD0 rs1; grind)
      | grind

theorem rule10_fractional_complex : CRule.HoldsF rule10 .complex :=
  rule10_substF Laws.complex openMaps_complex

end OSR.Rubi.S4_3_1_1
