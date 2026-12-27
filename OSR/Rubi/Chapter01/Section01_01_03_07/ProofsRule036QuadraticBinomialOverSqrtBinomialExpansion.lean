module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRule036
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients.conditions rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients.body rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients.result rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, ⟨H6, Hr⟩, Hz⟩ := hc
  have Hp : ∀ p, P.powDefined (b * a⁻¹) p := fun p =>
    L.root_pow _ p Hr fun h => Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H7, H8⟩ := hF
  refine ⟨⟨⟨⟨H4, Or.inr (Hp _)⟩, H7, H8⟩, ⟨H4, Or.inr (Hp _)⟩, H7, H8⟩,
      ⟨⟨⟨H4, Or.inr (Hp _)⟩, ⟨H4, Or.inr (Hp _)⟩,
      mul_ne_zero (by norm_num) ((L.pow_ne (Hp _)))⟩, ⟨H4, Or.inr (Hp _)⟩,
      ⟨H4, Or.inr (Hp _)⟩, mul_ne_zero (by norm_num) ((L.pow_ne (Hp _)))⟩,
      ?_⟩
  have hx1 : P.pow (b * a⁻¹) 4⁻¹ ≠ 0 := (L.pow_ne (Hp _))
  generalize P.pow (b * a⁻¹) 4⁻¹ = X1 at *
  generalize I.root (a + b * x ^ 8) 2 = X2 at *
  field_simp
  ring

theorem rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients_holds_real : rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
