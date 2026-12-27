module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRule011
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.DefinedCondition

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.conditions rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.body rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.result rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hv hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, H2, -, H3, H4, H5, H6, H7, H8, H9, -⟩ := hc
  have Hr : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by tauto
  obtain ⟨H10, H11⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H11 (by linear_combination (d + e * x ^ 2) * h)
  have hn3 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn4 : 4 * a * (a * e ^ 2 - b * d * e + c * d ^ 2) ≠ 0 := by
    rw [show 4 * a * (a * e ^ 2 - b * d * e + c * d ^ 2) = 4 * a * (a * e ^ 2 - b * d * e + c
        * d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn3)
  have hn5 : 2 * a * e - b * d - d * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn4 (by
    linear_combination (2 * a * e - b * d + d * I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + d ^ 2
        * L.root_sq _ (Hr))
  have hn6 : 2 * a * e + -1 * d * (b + I.root (b ^ 2 + -1 * 4 * a
      * c) 2) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨H10, hn1⟩, Hr, H10, H11⟩, ⟨⟨Hr,
      Hr, hn6⟩, Hr, hn6⟩, ?_⟩
  have hn7 : d + e * x ^ 2 ≠ 0 := fun h => H11 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  generalize eD1 : 2 * a * e + -1 * d * (b + X2) = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.heads rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.heads],
    fun E _ => rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.heads rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients.heads],
    fun E _ => rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
