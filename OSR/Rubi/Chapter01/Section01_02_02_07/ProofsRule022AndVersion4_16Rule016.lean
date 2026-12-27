module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRule022AndVersion4_16Rule016
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_07Rule022QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule022QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.conditions rubi01_02_02_07Rule022QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.body rubi01_02_02_07Rule022QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.result rubi01_02_02_07Rule022QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule022QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H8, hn1⟩, H8, H9⟩, ⟨H5, H5⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_07Rule022QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_real : rubi01_02_02_07Rule022QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_02_02_07Rule022QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_07Rule022QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_complex : rubi01_02_02_07Rule022QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_07Rule022QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.conditions rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.body rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.result rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H8, hn1⟩, H8, H9⟩, ⟨H5, H5⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_real : rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_complex : rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_07Version4_16Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
