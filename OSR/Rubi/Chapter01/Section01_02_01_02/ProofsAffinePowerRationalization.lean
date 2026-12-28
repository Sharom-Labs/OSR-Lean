module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules084To128WithRootsOfQuadraticAndGeneralForms
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints

@[expose] public section
noncomputable section

/-! # Rationalizing the written affine power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Away from the written excluded point the rationalized base is exactly the inverse of the source base. -/
def rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders : CalculusRule := { rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:126"
  conditions := [] }

noncomputable def rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders.heads : List HeadSemantics := rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders.conditions rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders.body rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders.excluded := by
  refine L.excluded_point_isolated fun env _ x hN => ?_
  simp only [rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders, rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  by_cases he : -e = 0
  · have he' : e = 0 := neg_eq_zero.mp he
    have hd : d ≠ 0 := L.pow.ne_zero _ _ (by simpa [he'] using hN.self_of_nhds.1)
    exact Filter.Eventually.of_forall (by simpa [he'] using hd)
  · refine (eventually_ne_zero_linear (d) (b := -e) he x).mono fun y h h0 => ?_
    exact h (by linear_combination h0)

theorem rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders_holds_of_laws {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLawsNearPoint I P) (S : OSR.Toolkit.PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders.conditions (undefinedAtZerosOf rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders.body rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders.excluded) rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders.result rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders.excluded (by decide) fun env _ x hN => ?_
  simp only [rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders, rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, Hx⟩ := hF
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn2 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn3 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.pow.ne_zero _ _ H6))
  have hinv : d * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ + -1 * e * x * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ = (d + e * x)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    generalize hD : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D at *
    field_simp
    linear_combination hD
  have hp := S.inv (d + e * x) m H6
  rw [hinv]
  simp only [neg_mul, one_mul] at hn3 ⊢
  exact ⟨⟨H7, ⟨hn3, hn3⟩, hp.1⟩, by rw [hp.2]; ring⟩

theorem rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders.heads rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders.heads, rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => ⟨rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (OSR.Toolkit.PowerIdentities.realWithHeads E)⟩⟩

theorem rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders.heads rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders.heads, rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewriting.heads],
      fun E _ => ⟨rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_02_01_02Version4_16Rule126LinearPowerTimesQuadraticBinomialPowerRewritingAtDefinedOrders_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (OSR.Toolkit.PowerIdentities.complexWithHeads E)⟩⟩

end OSR.Rubi
