module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_01.StatedRules001To015
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.3.1.1: substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitution.conditions rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitution.body rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitution.result
      rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitution.integrals rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitution.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitution] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (c + d * x)
  have c0 : I.cos (c + d * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (c + d * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have hr1 : I.rootDefined (a + b * I.tan (c + d * x)) 2 := by assumption
  have n1 : a + b * I.tan (c + d * x) ≠ 0 := by
    have := L.root_sq _ hr1
    first
      | assumption
      | grind
      | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at h0; field_simp at h0; grind)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne_zero hr1 n1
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

theorem rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
