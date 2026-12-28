module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_08.StatedRules001To017
public import OSR.Rubi.Chapter01.Section01_02_02_08.StatedRules007To021
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints

@[expose] public section
noncomputable section

/-! # Drop the selection tests in the affine-divisor quartic rewrites -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}


/-- Use the source power domain, without a branch-selection order test. -/
def rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests : CalculusRule := { rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion with
  id := "integration.rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:5"
  conditions := [] }

noncomputable def rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.heads

theorem rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.conditions rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.body rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests, rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  by_cases he : e = 0
  · have hd := hN.self_of_nhds
    simp [he] at hd ⊢
    tauto
  have hn1 : -e ≠ 0 := fun h => he (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.conditions (undefinedAtZerosOf rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.body rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.excluded) rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.result rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests, rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hF := hN.self_of_nhds
  obtain ⟨⟨H7, H8⟩, Hx⟩ := hF
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H8)
  refine ⟨⟨⟨H7, hn2⟩, H7, hn2⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = Q at *
  generalize eD2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD2 eD3
  ring

theorem rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.heads rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.heads, rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.heads], fun E _ => ⟨rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.heads rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.heads, rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansion.heads], fun E _ => ⟨rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_02_02_08Rule005QuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩


/-- Use the source power domain, without a branch-selection order test. -/
def rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests : CalculusRule := { rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion with
  id := "integration.rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:6"
  conditions := [] }

noncomputable def rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.heads

theorem rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.conditions rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.body rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests, rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  by_cases he : e = 0
  · have hd := hN.self_of_nhds
    simp [he] at hd ⊢
    tauto
  have hn1 : -e ≠ 0 := fun h => he (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.conditions (undefinedAtZerosOf rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.body rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.excluded) rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.result rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests, rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, Hx⟩ := hF
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H7)
  refine ⟨⟨⟨H6, hn2⟩, H6, hn2⟩, ?_⟩
  generalize P.pow (a + c * x ^ 4) p = Q at *
  generalize eD2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD2 eD3
  ring

theorem rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.heads rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.heads, rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.heads], fun E _ => ⟨rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.heads rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.heads, rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansion.heads], fun E _ => ⟨rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_02_02_08Rule006QuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩


/-- Use the source power domain, without a branch-selection order test. -/
def rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests : CalculusRule := { rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion with
  id := "integration.rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:12"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])] }

noncomputable def rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.heads

theorem rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.conditions rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.body rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests, rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  by_cases he : e = 0
  · have hd := hN.self_of_nhds
    simp [he] at hd ⊢
    tauto
  have hn1 : -e ≠ 0 := fun h => he (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.conditions (undefinedAtZerosOf rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.body rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.excluded) rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.result rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests, rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, Hx⟩ := hF
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H9)
  refine ⟨⟨⟨⟨H7, H8⟩, hn2⟩, ⟨H7, H8⟩, hn2⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = Q at *
  generalize eD2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD2 eD3
  ring

theorem rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.heads rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.heads, rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.heads, Heads.isPolynomial],
      fun E _ => ⟨rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E), rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.heads rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests.heads, rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansion.heads, Heads.isPolynomial],
      fun E _ => ⟨rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E), rubi01_02_02_08Rule020PolynomialTimesQuarticTrinomialPowerOverLinearExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩


/-- Use the source power domain, without a branch-selection order test. -/
def rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests : CalculusRule := { rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion with
  id := "integration.rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p:13"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])] }

noncomputable def rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.heads : List HeadSemantics := rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.heads

theorem rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.conditions rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.body rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests, rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  by_cases he : e = 0
  · have hd := hN.self_of_nhds
    simp [he] at hd ⊢
    tauto
  have hn1 : -e ≠ 0 := fun h => he (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.conditions (undefinedAtZerosOf rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.body rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.excluded) rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.result rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests, rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, Hx⟩ := hF
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H8)
  refine ⟨⟨⟨⟨H6, H7⟩, hn2⟩, ⟨H6, H7⟩, hn2⟩, ?_⟩
  generalize P.pow (a + c * x ^ 4) p = Q at *
  generalize eD2 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD2 eD3
  ring

theorem rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.heads rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.heads, rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.heads, Heads.isPolynomial],
      fun E _ => ⟨rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E), rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.heads rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests.heads, rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansion.heads, Heads.isPolynomial],
      fun E _ => ⟨rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E), rubi01_02_02_08Rule021PolynomialTimesQuarticBinomialPowerOverLinearExpansionWithoutSelectionTests_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

end OSR.Rubi
