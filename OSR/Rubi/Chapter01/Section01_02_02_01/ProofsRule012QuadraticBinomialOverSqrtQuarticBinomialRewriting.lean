module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRule012
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewritingAnyCoefficients.conditions rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewritingAnyCoefficients.body rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewritingAnyCoefficients.result rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewritingAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨hq, ha, hd, -⟩ := hc
  obtain ⟨h1, h0⟩ := hF
  have h6 : a + c * x ^ 4 = a * ((1 + e * x ^ 2 * d⁻¹) * (1 + -1 * e * x ^ 2 * d⁻¹)) := by
    field_simp
    linear_combination x ^ 4 * hq
  rw [h6] at h1 h0 ⊢
  obtain ⟨h9, h10⟩ := L.root_mul_eq_root_mul_root _ _ ha h1
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.root_mul_of_positive_weighted_sum (1 + e * x ^ 2 * d⁻¹) (1 + -1 * e * x ^ 2 * d⁻¹) 1 1 h11 h11 (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h9
  rw [h10, h12.2 h9] at h0 ⊢
  have h15 := left_ne_zero_of_mul h0
  have h16 := left_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have h17 := right_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have h18 : d + e * x ^ 2 = d * I.root (1 + e * x ^ 2 * d⁻¹) 2 ^ 2 := by
    rw [L.root_sq _ h13]; field_simp
  rw [h18]
  exact ⟨⟨⟨hd, h13⟩, ⟨hd, h14⟩, h17⟩, ⟨(L.root_of_pos a ha).1, h15⟩, by field_simp⟩

theorem rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewritingAnyCoefficients_holds_real : rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewritingAnyCoefficients.HoldsForAllExponents .real := rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewritingAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewritingAnyCoefficients_holds_complex : rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewritingAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_01Rule012QuadraticBinomialOverSqrtQuarticBinomialRewritingAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.complex

end OSR.Rubi
