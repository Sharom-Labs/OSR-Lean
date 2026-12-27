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

theorem rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion.body) rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion.result rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨H1, H2⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn3, ⟨H3, H4, H5⟩⟩ := hF
  have hn4 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 ≠ 0 := fun h => H5 (by linear_combination (d + e * x) * h)
  have hn6 : d + e * x ≠ 0 := fun h => H5 (by linear_combination I.root (f + g * x) 2 * h)
  have hn7 : (d + e * x) * I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show (d + e * x) * I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H3 hn4)) (hn5)) (hn6)
  have hn8 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H3 hn4)) (hn5)
  refine ⟨⟨⟨⟨H4, H3⟩, hn7⟩, ⟨H4, H3⟩, hn8⟩, ⟨pow_ne_zero _ (H2), pow_ne_zero _ (H2)⟩, ?_⟩
  have hx1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H3 hn4)
  have hn9 : d + e * x ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H3
  generalize I.root (a + b * x + c * x ^ 2) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  obtain rfl : a = -(b * x) - c * x ^ 2 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion.conditions rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion.body rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have h0 := hc.1
  by_cases h2 : c = 0
  · by_cases h1 : b = 0
    · exact .of_forall fun y => by simp_all
    · exact (eventually_ne_zero_linear a h1 x).mono fun y h => by simpa [h2] using h
  · exact eventually_ne_zero_quadratic a b h2 x

theorem rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion.heads rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion.heads rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

end

end OSR.Rubi
