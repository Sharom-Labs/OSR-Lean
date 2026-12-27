module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRule012
public import OSR.Toolkit.LinearCombinationNear

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.conditions rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.body rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.result rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨h5, -⟩, -, -, -, -, -, -, -, -, -, h0⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h2
  refine ⟨⟨⟨h1, h4⟩, h5, h1, h2⟩, ⟨⟨h5, h5, h0⟩, h5, h0⟩, ?_⟩
  generalize I.root (-1 * a * c) 2 = s at *
  generalize I.root (a + c * x ^ 4) 2 = X at *
  generalize eA : d + e * x ^ 2 = A' at *
  generalize eB : a * e + -1 * d * s = B' at *
  field_simp
  subst eA eB
  ring

theorem rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_real : rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.complex

end OSR.Rubi
