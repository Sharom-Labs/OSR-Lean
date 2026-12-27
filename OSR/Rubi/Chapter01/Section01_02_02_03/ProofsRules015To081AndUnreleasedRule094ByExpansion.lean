module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules015To081AndUnreleasedRule094
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Data.String.Basic
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients.conditions rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients.body rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients.result rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨H1, -, H2, H3, H4, H5, Hr, -⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hn1 : c * (a + c * x ^ 4) ≠ 0 := by
    rw [show c * (a + c * x ^ 4) = c * (a + c * x ^ 4) by ring]
    exact mul_ne_zero (H5) (H7)
  have hn2 : c * x ^ 2 - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : I.root (-1 * a * c) 2 + -1 * c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : c * x ^ 2 + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn5 : I.root (-1 * a * c) 2 + c * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5))))
  refine ⟨⟨⟨H6, Hr, hn3⟩, H6, Hr, hn5⟩,
      ⟨⟨Hr, hn6⟩, Hr, hn6⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne_zero Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)))
  have hs1 := L.root_sq _ Hr
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (-1 * a * c) 2 = X2 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X2 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 + -1 * c * x ^ 2 = D1 at *
  generalize eD2 : X2 + c * x ^ 2 = D2 at *
  generalize eD3 : X2 ^ 2 / -c + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients_holds_real : rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_02_02_03Rule027QuadraticBinomialPowerOverQuarticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.conditions rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.body rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.result rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, H2, H3, H4, H5, H6, Hr, Hz⟩ := hc
  have hq_1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ^ 2 = (-1) * 4 * a * c + b ^ 2 := by
    rw [L.root_sq _ (Hr)]; ring
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hF)
  have hn2 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2)
        * (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2) * (b + 2 * c
        * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  have hn6 : 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 = 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) (Hz)
  refine ⟨⟨⟨Hr, hn3⟩, Hr, hn5⟩,
      ⟨⟨Hr, hn6⟩, Hr, hn6⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := Hz
  have hs1 := L.root_sq _ (Hr)
  have hn7 : ((-1) * 4 * c) ≠ 0 := by
    rw [show ((-1) * 4 * c) = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H6)
  have hd1 : ((-1) * 4 * c) ≠ 0 := hn7
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  obtain rfl : a = (-b ^ 2 + X1 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H4).1
  generalize eD1 : b * 2⁻¹ + -1 * X1 * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X1 * 2⁻¹ + c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X1 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_real : rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.conditions rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.body rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.result rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, -⟩ := hc
  have Hr : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by tauto
  obtain ⟨H7, H8⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H8 (by linear_combination (d + e * x ^ 2) * h)
  have hn3 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn4 : 4 * c * (a * e ^ 2 - b * d * e + c * d ^ 2) ≠ 0 := by
    rw [show 4 * c * (a * e ^ 2 - b * d * e + c * d ^ 2) = 4 * c * (a * e ^ 2 - b * d * e + c
        * d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn3)
  have hn5 : b * e - 2 * c * d - e * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn4 (by
    linear_combination (b * e - 2 * c * d + e * I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + e ^ 2
        * L.root_sq _ (Hr))
  have hn6 : 2 * c * d + -1 * e * (b + -1 * I.root (b ^ 2 + -1 * 4 * a
      * c) 2) ≠ 0 := fun h => hn5 (by linear_combination -h)
  refine ⟨⟨⟨H7, hn1⟩, Hr, H7, H8⟩, ⟨⟨Hr, hn6⟩,
      Hr, hn6⟩, ?_⟩
  have hn7 : d + e * x ^ 2 ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  generalize eD1 : 2 * c * d + -1 * e * (b + -1 * X2) = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.heads rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.heads],
    fun E _ => rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.heads rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.heads],
    fun E _ => rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.conditions rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.body rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.result rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H8, hn1⟩, H6, H8, H9⟩, ⟨⟨H6, H7⟩,
      H6, H7⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  generalize eD1 : 2 * c * d + -1 * e * (b + -1 * X1) = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_real : rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients.conditions rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients.body rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients.result
      rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  obtain ⟨H2, hr, hr0⟩ := hc
  have hs := L.root_sq _ hr
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = Q at *
  obtain ⟨H3, H5⟩ := hF
  have hprod : (b + -1 * Q + 2 * c * x ^ 2) * (b + Q + 2 * c * x ^ 2) =
      4 * c * (a + b * x ^ 2 + c * x ^ 4) := by linear_combination -hs
  have h4 : (4 : 𝕜) ≠ 0 := by norm_num
  have h12 := mul_ne_zero (mul_ne_zero h4 H2) H5
  rw [← hprod] at h12
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (d + e * x ^ 2) q = W
  have k1 : (a + b * x ^ 2 + c * x ^ 4)⁻¹ =
      4 * c * ((b + -1 * Q + 2 * c * x ^ 2)⁻¹ * (b + Q + 2 * c * x ^ 2)⁻¹) := by
    have h4 : 4 * c ≠ 0 := mul_ne_zero h4 H2
    rw [← mul_inv, hprod, mul_inv, mul_inv_cancel_left₀ h4]
  have k2 : ∀ u w : 𝕜, u ≠ 0 → w ≠ 0 → u⁻¹ - w⁻¹ = (w - u) * (u⁻¹ * w⁻¹) := fun u w hu hw => by
    field_simp
  have k3 := k2 _ _ h1 h2
  have k4 := mul_inv_cancel₀ hr0
  rw [k1]
  generalize (b + -1 * Q + 2 * c * x ^ 2)⁻¹ = X at *
  generalize (b + Q + 2 * c * x ^ 2)⁻¹ = Y at *
  linear_combination 2 * c * W * Q⁻¹ * k3 + 4 * c * W * (X * Y) * k4

theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_real : rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex :=
  rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients.conditions rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients.body rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients.result rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, Hr, Hz⟩ := hc
  have Hd : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  have hF := hN.self_of_nhds
  obtain ⟨H8, H9⟩ := hF
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => Hd (by linear_combination -1 * h)
  have hn2 : (b) ^ 2 - 4 * (a) * (c) ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hr1 : a + b * x ^ 2 + c
      * x ^ 4 ≠ 0 := L.even_quartic_radicand_ne_zero (a := a) (b := b) (c := c) (f := fun y => a + b
      * y ^ 2 + c * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H3 hn2
  have hn4 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero H8 hr1)) (H9)
  refine ⟨⟨⟨Hr, H8, (L.root_ne_zero H8 hr1)⟩, ⟨Hr,
      Hr⟩, H8, hn4⟩, ⟨mul_ne_zero (by norm_num) (H7),
      mul_ne_zero (by norm_num) (H7)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := (L.root_ne_zero Hr (Hd))
  have hx2 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero H8 hr1)
  have hs1 := L.root_sq _ H8
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients_holds_real : rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.complex

end OSR.Rubi
