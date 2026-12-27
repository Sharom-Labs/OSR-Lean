module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules068To093WithSqrtOfLinearOrQuadratic
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: reductions with denominators as their only conditions -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.body) rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.result rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn3, ⟨⟨H5, H6⟩, H7⟩⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn4 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn6 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H3
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn7 : f + g * x ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hn4)) ((L.root_ne_zero H6 hn7))
  refine ⟨⟨H5, ⟨H6, H7⟩, hn8⟩, ⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, mul_ne_zero (H2) (H4)⟩, mul_ne_zero (H2) (H4)⟩, fun _ => hn7, fun _ => hn4⟩, ?_⟩
  have hx1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hn4)
  have hx2 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero H6 hn7)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) - c * x ^ 2 + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(b * x) - c * x ^ 2 + X3 ^ 2) + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : 2 * m + 5 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.conditions rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.body rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have h0 := hc.1
  by_cases h2 : c = 0
  · by_cases h1 : b = 0
    · exact .of_forall fun y => by simp_all
    · exact (eventually_ne_zero_linear a h1 x).mono fun y h => by simpa [h2] using h
  · exact eventually_ne_zero_quadratic a b h2 x

theorem rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.body) rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.result rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "f" = f, env "g" = g at *
  obtain ⟨H1, H2, H3⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn4, ⟨⟨H4, H5⟩, H6, H7⟩⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have hp1 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn5 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H5 hn5)) (H7)
  refine ⟨⟨hp2.1, ⟨H6, H5⟩, hn6⟩, ⟨⟨⟨⟨⟨H4, H6⟩, H5⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, fun _ => hn1, fun _ => hn5⟩, ?_⟩
  have hx1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H5 hn5)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  obtain rfl : a = -(b * x) - c * x ^ 2 + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X3 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(b * x) - c * x ^ 2 + X2 ^ 2) + b * x + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * m + 3 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.conditions rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.body rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have h0 := hc.1
  by_cases h2 : c = 0
  · by_cases h1 : b = 0
    · exact .of_forall fun y => by simp_all
    · exact (eventually_ne_zero_linear a h1 x).mono fun y h => by simpa [h2] using h
  · exact eventually_ne_zero_quadratic a b h2 x

theorem rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.heads rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.heads rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

end

end OSR.Rubi
