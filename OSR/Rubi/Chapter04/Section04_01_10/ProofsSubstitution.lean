module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules009To032
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.1.10: substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_10Rule010SinOverSqrtLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_01_10Rule010SinOverSqrtLinearSubstitution.conditions rubi04_01_10Rule010SinOverSqrtLinearSubstitution.body rubi04_01_10Rule010SinOverSqrtLinearSubstitution.result
      rubi04_01_10Rule010SinOverSqrtLinearSubstitution.integrals rubi04_01_10Rule010SinOverSqrtLinearSubstitution.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_10Rule010SinOverSqrtLinearSubstitution] at hc hF ⊢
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
  have rn1 := L.root_ne_zero hr1 n1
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

theorem rubi04_01_10Rule010SinOverSqrtLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_10Rule010SinOverSqrtLinearSubstitution .real := rubi04_01_10Rule010SinOverSqrtLinearSubstitution_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_01_10Rule010SinOverSqrtLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_10Rule010SinOverSqrtLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_10Rule010SinOverSqrtLinearSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
