module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRule050
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients.conditions rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients.body rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients.result rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H5, H6, H7⟩ := hF
  have hr1 : a + b * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hn2 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H5 hr1)) (H7)
  refine ⟨⟨⟨H6, H5, (L.root_ne_zero H5 hr1)⟩, ⟨H5, H6⟩, hn2⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H5 hr1)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize I.root (c + d * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients_holds_real : rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients_holds_complex : rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.complex

end OSR.Rubi
