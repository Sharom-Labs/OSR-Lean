module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
public import OSR.Toolkit.SubstitutionDomain
import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules001To003WithPowersOfSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules004To005WithPowersOfSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules006To013OfPowersOfSinAndLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules015To018WithPowersOfLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules019To026OfPowerOfLinearInSinByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules027To040OfLinearInSin -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.1.1.1: substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution.conditions rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution.body rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution.result
      rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution.integrals rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (c + d * x)
  have hr1 : I.rootDefined (a + b * I.sin (c + d * x)) 2 := by assumption
  have n1 : a + b * I.sin (c + d * x) ≠ 0 := by
    have := L.root_sq _ hr1
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne_zero hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have rq1 : I.root (a + b * I.sin (c + d * x)) 2 ^ 4 = (a + b * I.sin (c + d * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs1]
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬a = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have p3 : ¬d = 0 := by first | assumption | grind
  have cj : (b * I.cos (c + d * x)) ^ 2 = 1 * ((a + b * I.sin (c + d * x)) * (a + -1 * (b * I.sin (c + d * x)))) := by
    have ha := L.fn.sq
    try simp only [L.fn.csc_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.tan_eq]
    field_simp
    grind
  have yy : (b * I.cos (c + d * x) * (I.root (a + b * I.sin (c + d * x)) 2)⁻¹) ^ 2 = 1 * (a + -1 * (b * I.sin (c + d * x))) := by
    rw [mul_pow, cj, inv_pow]
    try rw [mul_pow]
    simp only [*]
    field_simp
  have yz : (b * I.cos (c + d * x) * (I.root (a + b * I.sin (c + d * x)) 2)⁻¹) ^ 4 = (1 * (a + -1 * (b * I.sin (c + d * x)))) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, yy]
  have dd0 : ¬2 * a + -1 * (b * I.cos (c + d * x) * (I.root (a + b * I.sin (c + d * x)) 2)⁻¹) ^ 2 = 0 := by
    intro h0
    try simp only [yy, yz, rs1, rq1] at h0
    generalize hB0 : a + b * I.sin (c + d * x) = B0 at *
    try field_simp at h0
    clear * - h0 q0 rel0 p1 p2 p3 cj n1 hB0
    grind
  have ev0 : ∀ᶠ w in 𝓝 (b * I.cos (c + d * x) * (I.root (a + b * I.sin (c + d * x)) 2)⁻¹), 2 * a + -1 * w ^ 2 ≠ 0 :=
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
    generalize hD0 : 2 * a + -1 * (b * I.cos (c + d * x) * (I.root (a + b * I.sin (c + d * x)) 2)⁻¹) ^ 2 = D0 at *
    try simp only [yy, yz, rs1, rq1] at hD0
    generalize hB0 : a + b * I.sin (c + d * x) = B0 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, mul_pow, rs1, rq1]
    field_simp
    try field_simp at hD0
    try simp only [rs1, rq1]
    first
      | (clear * - q0 rel0 cj hD0 hB0; grind)
      | (clear * - q0 rel0 cj p1 p2 p3 hD0 hB0
         rcases (show b = a ∨ b = -a by grind) with rfl | rfl <;> (try field_simp at ⊢ hD0) <;> grind)
      | (clear * - q0 rel0 cj p1 p2 p3 hD0 hB0; grind)
      | (clear * - q0 rel0 p1 p2 p3 cj n1 hB0 hD0 rs1; grind)
      | grind

theorem rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
