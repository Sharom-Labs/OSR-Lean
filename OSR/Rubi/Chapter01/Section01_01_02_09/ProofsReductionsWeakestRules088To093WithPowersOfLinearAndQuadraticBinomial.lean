module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules066To090WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: reductions with denominators as their only conditions -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.body) rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.result rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H5⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn2, ⟨⟨H6, H7⟩, H8⟩⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn3 : a + c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H2
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn6 : f + g * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H8 hn3)) ((L.root_ne_zero H7 hn6))
  refine ⟨⟨hp1.1, ⟨H7, H8⟩, hn7⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, H8⟩, mul_ne_zero (H1) (H5)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H5)⟩, fun _ => hn6, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hn3)
  have hx2 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero H7 hn6)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.conditions rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.body rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c at *
  have h0 := hc.2.2.1
  by_cases h2 : c = 0
  · exact .of_forall fun y => by simp_all
  · exact (eventually_ne_zero_quadratic a 0 h2 x).mono fun y h => by simpa using h

theorem rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads], fun E _ => ⟨rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads], fun E _ => ⟨rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.body) rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.result rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "f" = f, env "g" = g at *
  obtain ⟨H1, H3, H4⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn3, ⟨⟨H5, H6⟩, H7, H8⟩⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H7 H8
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn4 : a + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H6 hn4)) (H8)
  have hn6 : d * g - e * f ≠ 0 := fun h => H4 (by linear_combination h)
  have hn7 : (m + 1) * (e * f + -1 * d * g) ≠ 0 := by
    rw [show (m + 1) * (e * f + -1 * d * g) = (-1) * (m + 1) * (d * g - e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn6)
  have hn8 : 2 * (m + 1) * (e * f + -1 * d * g) ≠ 0 := by
    rw [show 2 * (m + 1) * (e * f + -1 * d * g) = (-2) * (m + 1) * (d * g - e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn6)
  refine ⟨⟨hp1.1, ⟨H7, H6⟩, hn5⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, H6⟩, hn7⟩, hn8⟩, fun _ => hn1, fun _ => hn4⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H6 hn4)
  have hn9 : e * f + -1 * d * g ≠ 0 := fun h => hn6 (by linear_combination -h)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (a + c * x ^ 2) 2 = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  obtain rfl : a = -(c * x ^ 2) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X3 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(c * x ^ 2) + X2 ^ 2) + c * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : e * (-(g * x) + X3 ^ 2) + -1 * d * g = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.conditions rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.body rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c at *
  have h0 := hc.1
  by_cases h2 : c = 0
  · exact .of_forall fun y => by simp_all
  · exact (eventually_ne_zero_quadratic a 0 h2 x).mono fun y h => by simpa using h

theorem rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads], fun E _ => ⟨rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads], fun E _ => ⟨rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion.conditions rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion.body rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion.result rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : d + e * x ≠ 0 := fun h => H4 (by linear_combination (f + g * x) * h)
  have hn2 : d + e * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : f + g * x ≠ 0 := fun h => H4 (by linear_combination (d + e * x) * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : d * g - e * f ≠ 0 := fun h => H2 (by linear_combination h)
  have hn6 : e * (e * f + -1 * d * g) ≠ 0 := by
    rw [show e * (e * f + -1 * d * g) = (-1) * e * (d * g - e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn5)
  refine ⟨⟨⟨hp1.1, hn2⟩, hp1.1, hn4⟩, ⟨hn6, hn6⟩, ?_⟩
  have hn7 : e * f + -1 * d * g ≠ 0 := fun h => hn5 (by linear_combination -h)
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize eD1 : e * f + -1 * d * g = D1 at *
  generalize eD2 : a + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : f + g * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion_holds_real : rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion.HoldsForAllExponents .real := rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion_holds_complex : rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule088QuadraticBinomialPowerOverTwoLinearsExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
