module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedSubstitution
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.3.2.1: substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_02_01Rule011LinearInTanOverSqrtTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_03_02_01Rule011LinearInTanOverSqrtTanSubstitution.conditions rubi04_03_02_01Rule011LinearInTanOverSqrtTanSubstitution.body rubi04_03_02_01Rule011LinearInTanOverSqrtTanSubstitution.result
      rubi04_03_02_01Rule011LinearInTanOverSqrtTanSubstitution.integrals rubi04_03_02_01Rule011LinearInTanOverSqrtTanSubstitution.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_03_02_01Rule011LinearInTanOverSqrtTanSubstitution] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1 at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have hr1 : I.rootDefined (b * I.tan (e + f * x)) 2 := by assumption
  have n1 : b * I.tan (e + f * x) ≠ 0 := by
    have := L.root_sq _ hr1
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne_zero hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have rq1 : I.root (b * I.tan (e + f * x)) 2 ^ 4 = (b * I.tan (e + f * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs1]
  have u0 : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; grind
  have v0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have w0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have rel0 : c ^ 2 + -1 * d ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬c = 0 := by first | assumption | grind
  have p2 : ¬d = 0 := by first | assumption | grind
  have p3 : ¬f = 0 := by first | assumption | grind
  have p4 : ¬b = 0 := by first | assumption | grind
  have yy : ((c + -1 * d * I.tan (e + f * x)) * (I.root (b * I.tan (e + f * x)) 2)⁻¹) ^ 2 = (c + -1 * d * I.tan (e + f * x)) ^ 2 * (b * I.tan (e + f * x))⁻¹ := by
    simp only [mul_pow, inv_pow, mul_inv, rs1]
    try ring
  have yz : ((c + -1 * d * I.tan (e + f * x)) * (I.root (b * I.tan (e + f * x)) 2)⁻¹) ^ 4 = ((c + -1 * d * I.tan (e + f * x)) ^ 2 * (b * I.tan (e + f * x))⁻¹) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, yy]
  have dd0 : ¬2 * c * d + b * ((c + -1 * d * I.tan (e + f * x)) * (I.root (b * I.tan (e + f * x)) 2)⁻¹) ^ 2 = 0 := by
    intro h0
    try simp only [yy, yz, rs1, rq1] at h0
    generalize hB0 : b * I.tan (e + f * x) = B0 at *
    try field_simp at h0
    clear * - h0 u0 v0 w0 rel0 p1 p2 p3 p4 n1 hB0
    grind
  have ev0 : ∀ᶠ w in 𝓝 ((c + -1 * d * I.tan (e + f * x)) * (I.root (b * I.tan (e + f * x)) 2)⁻¹), 2 * c * d + b * w ^ 2 ≠ 0 :=
    (show ContinuousAt (fun w : 𝕜 => 2 * c * d + b * w ^ 2) _ by fun_prop).eventually_ne dd0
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
    generalize hD0 : 2 * c * d + b * ((c + -1 * d * I.tan (e + f * x)) * (I.root (b * I.tan (e + f * x)) 2)⁻¹) ^ 2 = D0 at *
    try simp only [yy, yz, rs1, rq1] at hD0
    generalize hB0 : b * I.tan (e + f * x) = B0 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, mul_pow, rs1, rq1]
    field_simp
    try field_simp at hD0
    try simp only [rs1, rq1]
    first
      | (clear * - u0 rel0 hD0 hB0; grind)
      | (clear * - u0 rel0 p1 p2 p3 p4 hD0 hB0
         rcases (show d = c ∨ d = -c by grind) with rfl | rfl <;> (try field_simp at ⊢ hD0) <;> grind)
      | (clear * - u0 rel0 p1 p2 p3 p4 hD0 hB0; grind)
      | (clear * - u0 v0 w0 rel0 p1 p2 p3 p4 n1 hB0 hD0 rs1; grind)
      | grind

theorem rubi04_03_02_01Rule011LinearInTanOverSqrtTanSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_02_01Rule011LinearInTanOverSqrtTanSubstitution .real := rubi04_03_02_01Rule011LinearInTanOverSqrtTanSubstitution_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_03_02_01Rule011LinearInTanOverSqrtTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_02_01Rule011LinearInTanOverSqrtTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule011LinearInTanOverSqrtTanSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

theorem rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitution.conditions rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitution.body rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitution.result
      rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitution.integrals rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitution.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitution] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1 at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have hr1 : I.rootDefined (b * I.tan (e + f * x)) 2 := by assumption
  have n1 : b * I.tan (e + f * x) ≠ 0 := by
    have := L.root_sq _ hr1
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne_zero hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have rq1 : I.root (b * I.tan (e + f * x)) 2 ^ 4 = (b * I.tan (e + f * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs1]
  have u0 : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; grind
  have v0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have w0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have rel0 : c ^ 2 + d ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬c = 0 := by first | assumption | grind
  have p2 : ¬d = 0 := by first | assumption | grind
  have p3 : ¬f = 0 := by first | assumption | grind
  have p4 : ¬b = 0 := by first | assumption | grind
  have dd0 : ¬b * c + -1 * d * I.root (b * I.tan (e + f * x)) 2 ^ 2 = 0 := by
    intro h0
    try simp only [rs1, rq1] at h0
    generalize hB0 : b * I.tan (e + f * x) = B0 at *
    try field_simp at h0
    clear * - h0 u0 v0 w0 rel0 p1 p2 p3 p4 n1 hB0
    grind
  have ev0 : ∀ᶠ w in 𝓝 (I.root (b * I.tan (e + f * x)) 2), b * c + -1 * d * w ^ 2 ≠ 0 :=
    (show ContinuousAt (fun w : 𝕜 => b * c + -1 * d * w ^ 2) _ by fun_prop).eventually_ne dd0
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
    generalize hD0 : b * c + -1 * d * I.root (b * I.tan (e + f * x)) 2 ^ 2 = D0 at *
    try simp only [rs1, rq1] at hD0
    generalize hB0 : b * I.tan (e + f * x) = B0 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, mul_pow, rs1, rq1]
    field_simp
    try field_simp at hD0
    try simp only [rs1, rq1]
    first
      | (clear * - u0 rel0 hD0 hB0; grind)
      | (clear * - u0 rel0 p1 p2 p3 p4 hD0 hB0; grind)
      | (clear * - u0 v0 w0 rel0 p1 p2 p3 p4 n1 hB0 hD0 rs1; grind)
      | grind

theorem rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

theorem rubi04_03_02_01Rule015LinearInTanOverSqrtTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_03_02_01Rule015LinearInTanOverSqrtTanSubstitution.conditions rubi04_03_02_01Rule015LinearInTanOverSqrtTanSubstitution.body rubi04_03_02_01Rule015LinearInTanOverSqrtTanSubstitution.result
      rubi04_03_02_01Rule015LinearInTanOverSqrtTanSubstitution.integrals rubi04_03_02_01Rule015LinearInTanOverSqrtTanSubstitution.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_03_02_01Rule015LinearInTanOverSqrtTanSubstitution] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1 at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have hr1 : I.rootDefined (b * I.tan (e + f * x)) 2 := by assumption
  have n1 : b * I.tan (e + f * x) ≠ 0 := by
    have := L.root_sq _ hr1
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne_zero hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have rq1 : I.root (b * I.tan (e + f * x)) 2 ^ 4 = (b * I.tan (e + f * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs1]
  have u0 : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; grind
  have v0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have w0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have p0 : ¬c ^ 2 + -1 * d ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬c ^ 2 + d ^ 2 = 0 := by first | assumption | grind
  have p2 : ¬c = 0 := by first | assumption | grind
  have p3 : ¬d = 0 := by first | assumption | grind
  have p4 : ¬f = 0 := by first | assumption | grind
  have p5 : ¬b = 0 := by first | assumption | grind
  have dd0 : ¬b ^ 2 + I.root (b * I.tan (e + f * x)) 2 ^ 4 = 0 := by
    intro h0
    try simp only [rs1, rq1] at h0
    generalize hB0 : b * I.tan (e + f * x) = B0 at *
    try field_simp at h0
    clear * - h0 u0 v0 w0 p0 p1 p2 p3 p4 p5 n1 hB0
    grind
  have ev0 : ∀ᶠ w in 𝓝 (I.root (b * I.tan (e + f * x)) 2), b ^ 2 + w ^ 4 ≠ 0 :=
    (show ContinuousAt (fun w : 𝕜 => b ^ 2 + w ^ 4) _ by fun_prop).eventually_ne dd0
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
    generalize hD0 : b ^ 2 + I.root (b * I.tan (e + f * x)) 2 ^ 4 = D0 at *
    try simp only [rs1, rq1] at hD0
    generalize hB0 : b * I.tan (e + f * x) = B0 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, mul_pow, rs1, rq1]
    field_simp
    try field_simp at hD0
    try simp only [rs1, rq1]
    first
      | (clear * - u0 hD0 hB0; grind)
      | (clear * - u0 p2 p3 p4 p5 hD0 hB0; grind)
      | (clear * - u0 v0 w0 p0 p1 p2 p3 p4 p5 n1 hB0 hD0 rs1; grind)
      | grind

theorem rubi04_03_02_01Rule015LinearInTanOverSqrtTanSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_02_01Rule015LinearInTanOverSqrtTanSubstitution .real := rubi04_03_02_01Rule015LinearInTanOverSqrtTanSubstitution_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_03_02_01Rule015LinearInTanOverSqrtTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_02_01Rule015LinearInTanOverSqrtTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule015LinearInTanOverSqrtTanSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

theorem rubi04_03_02_01Rule016LinearInTanOverSqrtOfLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_03_02_01Rule016LinearInTanOverSqrtOfLinearInTanSubstitution.conditions rubi04_03_02_01Rule016LinearInTanOverSqrtOfLinearInTanSubstitution.body rubi04_03_02_01Rule016LinearInTanOverSqrtOfLinearInTanSubstitution.result
      rubi04_03_02_01Rule016LinearInTanOverSqrtOfLinearInTanSubstitution.integrals rubi04_03_02_01Rule016LinearInTanOverSqrtOfLinearInTanSubstitution.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_03_02_01Rule016LinearInTanOverSqrtOfLinearInTanSubstitution] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have hr1 : I.rootDefined (a + b * I.tan (e + f * x)) 2 := by assumption
  have n1 : a + b * I.tan (e + f * x) ≠ 0 := by
    have := L.root_sq _ hr1
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne_zero hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have rq1 : I.root (a + b * I.tan (e + f * x)) 2 ^ 4 = (a + b * I.tan (e + f * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs1]
  have u0 : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; grind
  have v0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have w0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have p0 : ¬b * c + -1 * a * d = 0 := by first | assumption | grind
  have p1 : ¬a ^ 2 + b ^ 2 = 0 := by first | assumption | grind
  have p2 : ¬c ^ 2 + d ^ 2 = 0 := by first | assumption | grind
  have rel3 : 2 * a * c * d + -1 * b * (c ^ 2 + -1 * d ^ 2) = 0 := by first | assumption | grind
  have p4 : ¬d = 0 := by first | assumption | grind
  have p5 : ¬f = 0 := by first | assumption | grind
  have p6 : ¬a = 0 := by first | assumption | grind
  have p7 : ¬b = 0 := by first | assumption | grind
  have yy : ((b * c + -1 * 2 * a * d + -1 * b * d * I.tan (e + f * x)) * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹) ^ 2 = (b * c + -1 * 2 * a * d + -1 * b * d * I.tan (e + f * x)) ^ 2 * (a + b * I.tan (e + f * x))⁻¹ := by
    simp only [mul_pow, inv_pow, mul_inv, rs1]
    try ring
  have yz : ((b * c + -1 * 2 * a * d + -1 * b * d * I.tan (e + f * x)) * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹) ^ 4 = ((b * c + -1 * 2 * a * d + -1 * b * d * I.tan (e + f * x)) ^ 2 * (a + b * I.tan (e + f * x))⁻¹) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, yy]
  have dd0 : ¬2 * b * c * d + -1 * 4 * a * d ^ 2 + ((b * c + -1 * 2 * a * d + -1 * b * d * I.tan (e + f * x)) * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹) ^ 2 = 0 := by
    intro h0
    try simp only [yy, yz, rs1, rq1] at h0
    generalize hB0 : a + b * I.tan (e + f * x) = B0 at *
    try field_simp at h0
    clear * - h0 u0 v0 w0 p0 p1 p2 rel3 p4 p5 p6 p7 n1 hB0
    grind
  have ev0 : ∀ᶠ w in 𝓝 ((b * c + -1 * 2 * a * d + -1 * b * d * I.tan (e + f * x)) * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹), 2 * b * c * d + -1 * 4 * a * d ^ 2 + w ^ 2 ≠ 0 :=
    (show ContinuousAt (fun w : 𝕜 => 2 * b * c * d + -1 * 4 * a * d ^ 2 + w ^ 2) _ by fun_prop).eventually_ne dd0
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
    generalize hD0 : 2 * b * c * d + -1 * 4 * a * d ^ 2 + ((b * c + -1 * 2 * a * d + -1 * b * d * I.tan (e + f * x)) * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹) ^ 2 = D0 at *
    try simp only [yy, yz, rs1, rq1] at hD0
    generalize hB0 : a + b * I.tan (e + f * x) = B0 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, mul_pow, rs1, rq1]
    field_simp
    try field_simp at hD0
    try simp only [rs1, rq1]
    first
      | (clear * - u0 rel3 hD0 hB0; grind)
      | (clear * - u0 rel3 p4 p5 p6 p7 hD0 hB0; grind)
      | (clear * - u0 v0 w0 p0 p1 p2 rel3 p4 p5 p6 p7 n1 hB0 hD0 rs1; grind)
      | grind

theorem rubi04_03_02_01Rule016LinearInTanOverSqrtOfLinearInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_02_01Rule016LinearInTanOverSqrtOfLinearInTanSubstitution .real := rubi04_03_02_01Rule016LinearInTanOverSqrtOfLinearInTanSubstitution_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_03_02_01Rule016LinearInTanOverSqrtOfLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_02_01Rule016LinearInTanOverSqrtOfLinearInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule016LinearInTanOverSqrtOfLinearInTanSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

theorem rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionNondegenerate_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionNondegenerate.conditions rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionNondegenerate.body rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionNondegenerate.result
      rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionNondegenerate.integrals rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionNondegenerate.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionNondegenerate] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1 at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have hr1 : I.rootDefined (a + b * I.tan (e + f * x)) 2 := by assumption
  have n1 : a + b * I.tan (e + f * x) ≠ 0 := by
    have := L.root_sq _ hr1
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne_zero hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have hr2 : I.rootDefined (c + d * I.tan (e + f * x)) 2 := by assumption
  have n2 : c + d * I.tan (e + f * x) ≠ 0 := by
    have := L.root_sq _ hr2
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs2 := L.root_sq _ hr2
  have rn2 := L.root_ne_zero hr2 n2
  have h2 := L.root_pow _ 2⁻¹ hr2 n2
  have rp2 := L.pow_half _ n2
  have rq1 : I.root (a + b * I.tan (e + f * x)) 2 ^ 4 = (a + b * I.tan (e + f * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs1]
  have rq2 : I.root (c + d * I.tan (e + f * x)) 2 ^ 4 = (c + d * I.tan (e + f * x)) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, rs2]
  have u0 : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; grind
  have v0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have w0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have p0 : ¬b * c + -1 * a * d = 0 := by first | assumption | grind
  have rel1 : a ^ 2 + b ^ 2 = 0 := by first | assumption | grind
  have p2 : ¬c ^ 2 + d ^ 2 = 0 := by first | assumption | grind
  have p3 : ¬a = 0 := by first | assumption | grind
  have p4 : ¬b = 0 := by first | assumption | grind
  have p5 : ¬f = 0 := by first | assumption | grind
  have yy : (I.root (c + d * I.tan (e + f * x)) 2 * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹) ^ 2 = (c + d * I.tan (e + f * x)) * (a + b * I.tan (e + f * x))⁻¹ := by
    simp only [mul_pow, inv_pow, mul_inv, rs1, rs2]
    try ring
  have yz : (I.root (c + d * I.tan (e + f * x)) 2 * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹) ^ 4 = ((c + d * I.tan (e + f * x)) * (a + b * I.tan (e + f * x))⁻¹) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, yy]
  have dd0 : ¬a * c + -1 * b * d + -1 * 2 * a ^ 2 * (I.root (c + d * I.tan (e + f * x)) 2 * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹) ^ 2 = 0 := by
    intro h0
    try simp only [yy, yz, rs1, rs2, rq1, rq2] at h0
    generalize hB0 : a + b * I.tan (e + f * x) = B0 at *
    generalize hB1 : c + d * I.tan (e + f * x) = B1 at *
    try field_simp at h0
    clear * - h0 u0 v0 w0 p0 rel1 p2 p3 p4 p5 n1 n2 hB0 hB1
    grind
  have ev0 : ∀ᶠ w in 𝓝 (I.root (c + d * I.tan (e + f * x)) 2 * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹), a * c + -1 * b * d + -1 * 2 * a ^ 2 * w ^ 2 ≠ 0 :=
    (show ContinuousAt (fun w : 𝕜 => a * c + -1 * b * d + -1 * 2 * a ^ 2 * w ^ 2) _ by fun_prop).eventually_ne dd0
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
    generalize hD0 : a * c + -1 * b * d + -1 * 2 * a ^ 2 * (I.root (c + d * I.tan (e + f * x)) 2 * (I.root (a + b * I.tan (e + f * x)) 2)⁻¹) ^ 2 = D0 at *
    try simp only [yy, yz, rs1, rs2, rq1, rq2] at hD0
    generalize hB0 : a + b * I.tan (e + f * x) = B0 at *
    generalize hB1 : c + d * I.tan (e + f * x) = B1 at *
    try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, mul_pow, rs1, rs2, rq1, rq2]
    field_simp
    try field_simp at hD0
    try simp only [rs1, rs2, rq1, rq2]
    first
      | (clear * - u0 rel1 hD0 hB0 hB1; grind)
      | (clear * - u0 rel1 p3 p4 p5 hD0 hB0 hB1; grind)
      | (clear * - u0 v0 w0 p0 rel1 p2 p3 p4 p5 n1 n2 hB0 hB1 hD0 rs1 rs2; grind)
      | grind

theorem rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionNondegenerate_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
