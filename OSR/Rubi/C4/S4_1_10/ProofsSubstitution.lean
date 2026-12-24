module

public import OSR.Rubi.C4.S4_1_10.Stated2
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

/-! # Rubi section 4.1.10: substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi.S4_1_10

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule10_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) : AntiderivSubstHoldsF I P "x" rule10.conditions rule10.body rule10.result
      rule10.integrals rule10.substs := by
  refine L.slope_subst hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rule10] at hc hF ⊢
  generalize env "I1" = I1, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have q1 := L.fn.sq (f * I.root (c + d * x) 2 ^ 2 * d⁻¹)
  have hr1 : I.rootDefined (c + d * x) 2 := by assumption
  have n1 : c + d * x ≠ 0 := by
    have := L.root_sq _ hr1
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have rq1 : I.root (c + d * x) 2 ^ 4 = (c + d * x) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs1]
  have rel0 : d * e + -1 * c * f = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬d = 0 := by first | assumption | grind
  all_goals try constructorm* _ ∧ _
  all_goals try first
    | assumption
    | trivial
    | exact mul_ne_zero (by assumption) (by assumption)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try
    (refine .inl ?_
     simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]
     grind)
  all_goals
    refine Eq.trans ?_ (Eq.refl _)
    generalize hB0 : c + d * x = B0 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, mul_pow, rs1, rq1]
    field_simp
    try simp only [rs1, rq1]
    first
      | (clear * - q0 q1 rel0  hB0; grind)
      | (clear * - q0 q1 rel0 p1 p2  hB0; grind)
      | (clear * - q0 q1 rel0 p1 p2 n1 hB0  rs1; grind)
      | grind

theorem rule10_fractional_real : CRule.HoldsF rule10 .real := rule10_substF Laws.real openMaps_real

theorem rule10_fractional_complex : CRule.HoldsF rule10 .complex :=
  rule10_substF Laws.complex openMaps_complex

end OSR.Rubi.S4_1_10
