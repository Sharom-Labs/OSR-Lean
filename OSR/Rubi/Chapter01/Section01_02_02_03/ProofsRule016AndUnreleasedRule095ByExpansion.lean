module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRule016AndUnreleasedRule095
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.conditions rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.body rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.result rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6, ⟨-, Hr⟩, -⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : c = a * e ^ 2 / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hq_1 : (a * e ^ 2) * I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 ^ 2 = (-1)
      * 2 * a * d * e - b * d ^ 2 := by
    rw [L.root_sq _ Hr]; field_simp; ring
  have hn2 : a * d ^ 2 + a * e ^ 2 * x ^ 4 + b * d ^ 2 * x ^ 2 ≠ 0 := fun h => hF (by
    rw [show a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4 = (a * d ^ 2 + a * e ^ 2 * x ^ 4 + b
        * d ^ 2 * x ^ 2) * (1 / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hn3 : e ^ 2 * (a * d ^ 2 + a * e ^ 2 * x ^ 4 + b * d ^ 2 * x ^ 2) ≠ 0 := by
    rw [show e ^ 2 * (a * d ^ 2 + a * e ^ 2 * x ^ 4 + b * d ^ 2 * x ^ 2) = e ^ 2 * (a * d ^ 2 + a
        * e ^ 2 * x ^ 4 + b * d ^ 2 * x ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero _ H3) (hn2)
  have hn4 : -d + e * x ^ 2 - e * x * I.root (-2 * d * e⁻¹ + -1 * b * (a
      * e ^ 2 / d ^ 2)⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (a * e ^ 2 * (-d + e * x ^ 2 + e * x * I.root (-2 * d * e⁻¹ + -1 * b * (a
        * e ^ 2 / d ^ 2)⁻¹) 2)) * h + (e ^ 2 * x ^ 2) * hq_1)
  have hn5 : d * e⁻¹ + I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 * x + -1
      * x ^ 2 ≠ 0 := by
    rw [show d * e⁻¹ + I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 * x + -1
        * x ^ 2 = ((-1) * (-d + e * x ^ 2 - e * x * I.root (-2 * d * e⁻¹ + -1 * b * (a
        * e ^ 2 / d ^ 2)⁻¹) 2)) / (e) by (generalize I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (by norm_num) (hn4)) (H3)
  have hn6 : -d + e * x ^ 2 + e * x * I.root (-2 * d * e⁻¹ + -1 * b * (a
      * e ^ 2 / d ^ 2)⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (a * e ^ 2 * (-d + e * x ^ 2 - e * x * I.root (-2 * d * e⁻¹ + -1 * b * (a
        * e ^ 2 / d ^ 2)⁻¹) 2)) * h + (e ^ 2 * x ^ 2) * hq_1)
  have hn7 : d * e⁻¹ + -1 * I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 * x + -1
      * x ^ 2 ≠ 0 := by
    rw [show d * e⁻¹ + -1 * I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 * x + -1
        * x ^ 2 = ((-1) * (-d + e * x ^ 2 + e * x * I.root (-2 * d * e⁻¹ + -1 * b * (a
        * e ^ 2 / d ^ 2)⁻¹) 2)) / (e) by (generalize I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (by norm_num) (hn6)) (H3)
  have hn8 : 2 * a * e + b * d ≠ 0 := fun h => H1 (by
    rw [show b ^ 2 + -1 * 4 * a * (a * e ^ 2 / d ^ 2) = (2 * a * e + b * d) * (((-1) * 2 * a
        * e + b * d) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hn9 : -2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹ ≠ 0 := by
    rw [show -2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹ = ((-1) * d * (2 * a * e + b
        * d)) / (a * e ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn8)) (mul_ne_zero (H4) (pow_ne_zero _ H3))
  have hn10 : 2 * (a * e ^ 2 / d ^ 2) * I.root (-2 * d * e⁻¹ + -1 * b * (a
      * e ^ 2 / d ^ 2)⁻¹) 2 ≠ 0 := by
    rw [show 2 * (a * e ^ 2 / d ^ 2) * I.root (-2 * d * e⁻¹ + -1 * b * (a
        * e ^ 2 / d ^ 2)⁻¹) 2 = (2 * a * I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2
        * e ^ 2) / (d ^ 2) by (generalize I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 = X1 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) ((L.root_ne_zero Hr hn9))) (pow_ne_zero _ H3)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨⟨⟨H3, H6⟩, Hr⟩, ⟨H3, ⟨H3, H6⟩, Hr⟩, hn5⟩,
      ⟨⟨H3, H6⟩, Hr⟩, ⟨H3, ⟨H3, H6⟩, Hr⟩, hn7⟩, ⟨⟨⟨⟨H3,
      H6⟩, Hr⟩, hn10⟩, ⟨⟨H3, H6⟩, Hr⟩, hn10⟩, ?_⟩
  have hx1 : I.root (-2 * d * e⁻¹ + -1 * b * (a
      * e ^ 2 / d ^ 2)⁻¹) 2 ≠ 0 := (L.root_ne_zero Hr hn9)
  have hs1 : (a * e ^ 2) * I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 ^ 2 = -(d
      * (2 * a * e + b * d)) := by
    rw [L.root_sq _ Hr]; field_simp; ring
  have hn11 : -d ^ 2 ≠ 0 := by
    rw [show -d ^ 2 = (-1) * d ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  have hd1 : -d ^ 2 ≠ 0 := hn11
  generalize I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 = X1 at *
  obtain rfl : b = (2 * a * d * e + a * e ^ 2
      * X1 ^ 2) / -d ^ 2 := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H5).1
  generalize eD1 : d * e⁻¹ + X1 * x + -1 * x ^ 2 = D1 at *
  generalize eD2 : d * e⁻¹ + -1 * X1 * x + -1 * x ^ 2 = D2 at *
  generalize eD3 : a + (2 * a * d * e + a * e ^ 2 * X1 ^ 2) / -d ^ 2 * x ^ 2 + a * e ^ 2 / d ^ 2
      * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_real : rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.conditions rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.body rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.result
      rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients, rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨⟨hr, -⟩, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have h1 := mul_ne_zero_iff.1 H4
  refine ⟨by tauto, by tauto, ?_⟩
  obtain ⟨h2, h3⟩ := h1
  have h5 := H2.2
  generalize I.root (a + c * x ^ 4) 2 = R at *
  generalize I.root (-1 * a * c) 2 = Q at *
  field_simp
  ring

theorem rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_real : rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.HoldsForAllExponents .real :=
  rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex :=
  rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
