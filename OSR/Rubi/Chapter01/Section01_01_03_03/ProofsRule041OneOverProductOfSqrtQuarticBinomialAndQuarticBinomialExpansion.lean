module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRule041
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients.conditions rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients.body rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients.result rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, ⟨H6, Hr⟩, -⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hq_1 : c * I.root (-1 * d * c⁻¹) 2 ^ 2 = -d := by
    rw [L.root_sq _ Hr]; field_simp
  have hn1 : I.root (a + b * x ^ 4) 2 ≠ 0 := fun h => H8 (by
    linear_combination -(c * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 - 1) * (x ^ 2 * I.root (-1 * d
        * c⁻¹) 2 + 1)) * h + (x ^ 4 * I.root (a + b * x ^ 4) 2) * hq_1)
  have hn2 : x ^ 2 * I.root (-1 * d * c⁻¹) 2 - 1 ≠ 0 := fun h => H8 (by
    linear_combination -(c * I.root (a + b * x ^ 4) 2 * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 + 1))
        * h + (x ^ 4 * I.root (a + b * x ^ 4) 2) * hq_1)
  have hn3 : I.root (a + b * x ^ 4) 2 * (1 + -1 * I.root (-1 * d * c⁻¹) 2 * x ^ 2) ≠ 0 := by
    rw [show I.root (a + b * x ^ 4) 2 * (1 + -1 * I.root (-1 * d * c⁻¹) 2 * x ^ 2) = (-1)
        * I.root (a + b * x ^ 4) 2 * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : x ^ 2 * I.root (-1 * d * c⁻¹) 2 + 1 ≠ 0 := fun h => H8 (by
    linear_combination -(c * I.root (a + b * x ^ 4) 2 * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 - 1))
        * h + (x ^ 4 * I.root (a + b * x ^ 4) 2) * hq_1)
  have hn5 : I.root (a + b * x ^ 4) 2 * (1 + I.root (-1 * d * c⁻¹) 2 * x ^ 2) ≠ 0 := by
    rw [show I.root (a + b * x ^ 4) 2 * (1 + I.root (-1 * d * c⁻¹) 2 * x ^ 2) = I.root (a + b
        * x ^ 4) 2 * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 + 1) by ring]
    exact mul_ne_zero (hn1) (hn4)
  refine ⟨⟨⟨⟨H7, H4, Hr⟩, hn3⟩, ⟨H7, H4, Hr⟩, hn5⟩,
      ⟨mul_ne_zero (by norm_num) (H4), mul_ne_zero (by norm_num) (H4)⟩, ?_⟩
  have hx1 : I.root (-1 * d
      * c⁻¹) 2 ≠ 0 := (L.root_ne_zero Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (inv_ne_zero (H4))))
  have hn6 : 1 + -1 * I.root (-1 * d * c⁻¹) 2 * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn7 : 1 + I.root (-1 * d * c⁻¹) 2 * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn8 : c + d * x ^ 4 ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 4) 2 * h)
  have hn9 : c + d * x ^ 4 ≠ 0 := fun h => hn8 (by linear_combination h)
  have hs1 : c * I.root (-1 * d * c⁻¹) 2 ^ 2 = -d := by
    rw [L.root_sq _ Hr]; field_simp
  generalize I.root (a + b * x ^ 4) 2 = X1 at *
  generalize I.root (-1 * d * c⁻¹) 2 = X2 at *
  obtain rfl : d = -(c * X2 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * X2 * x ^ 2 = D1 at *
  generalize eD2 : 1 + X2 * x ^ 2 = D2 at *
  generalize eD3 : c + (-(c * X2 ^ 2)) * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients_holds_real : rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
