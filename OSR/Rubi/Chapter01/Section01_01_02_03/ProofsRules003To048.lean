module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules003To048
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients.conditions rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients.body
      rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients.result rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨hq, hs, hd⟩ := hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF
  have e1 : a + b * P.pow x n = b * d⁻¹ * (c + d * P.pow x n) := by
    field_simp
    linear_combination -hq
  rw [e1] at h1 ⊢
  obtain ⟨h4, h5, h6⟩ := L.scale _ _ p (hs.imp_right And.right) h1
  have p1 := L.pow_eq_of_two_exponent_integer_shift (e := p + q) 1 1 0 h5 h2.2 rfl (by push_cast; ring) rfl
  rw [h6, p1.2, zpow_one, zpow_one, zpow_zero]
  exact ⟨⟨h0, p1.1⟩, ⟨hd, h4⟩, by ring⟩

theorem rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients_holds_real : rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients.HoldsForAllExponents .real :=
  rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients_holds_off_all_cuts : rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients.HoldsOffAllCuts .complex :=
  rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients_holds_complex : rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients_holds_off_all_cuts

theorem rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients.conditions rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients.body rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients.result rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H5, H6, H7⟩ := hF
  have hr1 : a + b * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hn1 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H5 hr1)) (H7)
  refine ⟨⟨⟨⟨H5, H6⟩, hn1⟩, ⟨H5, H6⟩, hn1⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H5 hr1)
  have hs1 := L.root_sq _ H5
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize I.root (c + d * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients_holds_real : rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients_holds_complex : rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.complex

end OSR.Rubi
