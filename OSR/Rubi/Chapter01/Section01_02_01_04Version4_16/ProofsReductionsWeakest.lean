module

public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules001To109
public import OSR.Toolkit.HalfShift
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: reductions with denominators as their only conditions -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  refine ⟨⟨H3, H1, H2⟩, ?_⟩
  ring

theorem rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule042TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.conditions rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.body rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.result rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule048TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion.conditions rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion.body rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion.result rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + -1 * 2) (r := P.pow (f + g * x) n * ((f + g * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨hp1.1, hp2.1⟩, H4⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : a + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion_holds_real : rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion_holds_complex : rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting.conditions rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting.body rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting.result rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  refine ⟨⟨⟨H1, H2⟩, H3⟩, ?_⟩
  ring

theorem rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting_holds_real : rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting_holds_complex : rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule063TwoLinearPowersOverQuadraticRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.body) rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.result rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.conditions rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.body rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c at *
  have h0 := hc.2.2.1
  by_cases h2 : c = 0
  · exact .of_forall fun y => by simp_all
  · exact (eventually_ne_zero_quadratic a 0 h2 x).mono fun y h => by simpa using h

theorem rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_04Version4_16Rule069LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.body) rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.result rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hp1 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn4 : a + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H6 hn4)) (H8)
  refine ⟨⟨hp2.1, ⟨H7, H6⟩, hn5⟩, ⟨⟨⟨⟨⟨H5, H7⟩, H6⟩, mul_ne_zero (H3) (H4)⟩, mul_ne_zero (H3) (H4)⟩, fun _ => hn1, fun _ => hn4⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H6 hn4)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (a + c * x ^ 2) 2 = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  obtain rfl : a = -(c * x ^ 2) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X3 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(c * x ^ 2) + X2 ^ 2) + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * m + 3 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.conditions rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.body rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c at *
  have h0 := hc.1
  by_cases h2 : c = 0
  · exact .of_forall fun y => by simp_all
  · exact (eventually_ne_zero_quadratic a 0 h2 x).mono fun y h => by simpa using h

theorem rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule081LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule081LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.conditions rubi01_02_01_04Version4_16Rule081LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.body rubi01_02_01_04Version4_16Rule081LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.result rubi01_02_01_04Version4_16Rule081LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule081LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule081LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 2 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 3)⁻¹) 1 (-3) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 3) (r := P.pow (d + e * x) m * ((d + e * x) ^ 3)⁻¹) 1 (-3) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : 2 * m - 1 ≠ 0 := fun h => H3 (by linear_combination h)
  have hn2 : c * g * (2 * m + -1 * 1) ≠ 0 := by
    rw [show c * g * (2 * m + -1 * 1) = c * g * (2 * m - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : I.root (f + g * x) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn4 := L.ne_zero_of_root_ne_zero H5 hn3
  have hn5 : f + g * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (f + g * x) 2 * h)
  have hn7 := L.ne_zero_of_root_ne_zero H6 hn6
  have hn8 : a + c * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨hp3.1, ⟨H5, H6⟩, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, hn2⟩, hn2⟩, fun _ => hn5, fun _ => hn8⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn9 : 2 * m + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X2 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * m + -1 * 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_02_01_04Version4_16Rule081LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_real : rubi01_02_01_04Version4_16Rule081LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule081LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule081LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_complex : rubi01_02_01_04Version4_16Rule081LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule081LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated.conditions rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated.body rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated.result rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule094TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction.body rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction.result rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + c * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H4)
      (by push_cast; ring) (rfl)
  have hz1 : (d + e * x) ^ (2 * k1) = ((d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d + e * x) ^ (2 * k1) = ((d + e * x) ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜)) (r := P.pow (d + e * x) m * ((d + e * x) ^ k1) ^ 2) 1 (2 * k1) H5 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 2 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹ := hz3
  have hp6 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜) + -1) (r := P.pow (d + e * x) m * (((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹)) 1 (2 * k1 - 1) H5 rfl
      (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := 2 * (k1 : 𝕜)) (r := ((d + e * x) ^ k1) ^ 2) (2 * k1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  have hp9 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹) (2 * k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, and_true]
  refine ⟨⟨⟨H5, H6⟩, ⟨⟨hp5.1, hp1.1⟩, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1, mul_ne_zero (mul_ne_zero (H3) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, hp5.1, mul_ne_zero (mul_ne_zero (H3) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize (a + c * x ^ 2) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + n + 2 * (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion.conditions rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion.body rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion.result rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H4⟩, hp1.1, H3⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_real : rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_complex : rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PowAddHalfEqMulRootLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  obtain ⟨hr1, hp2⟩ := S (a + c * x ^ 2) p (by simpa using hc) H3
  have hv : a + c * x ^ 2 ≠ 0 := L.pow.ne_zero _ _ H3
  simp only [hp2.2, and_true]
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 hv)⟩, ⟨H1, H2⟩, hp2.1⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := L.root_ne_zero hr1 hv
  field_simp

theorem rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion.conditions rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion.body rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion.result rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : d + e * x ≠ 0 := fun h => H4 (by linear_combination (f + g * x) * h)
  have hn2 : d + e * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : f + g * x ≠ 0 := fun h => H4 (by linear_combination (d + e * x) * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, hn2⟩, hp1.1, hn4⟩, ⟨mul_ne_zero (H2) (H1), mul_ne_zero (H2) (H1)⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : e * f + -1 * d * g = D1 at *
  generalize eD2 : a + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : f + g * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion_holds_real : rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion_holds_complex : rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion.conditions rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion.body rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion.result rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨hp1.1, hp2.1⟩, H4⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : a + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion_holds_real : rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion_holds_complex : rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting.conditions rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting.body rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting.result rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  refine ⟨⟨⟨H1, H2⟩, H3⟩, ?_⟩
  ring

theorem rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting_holds_real : rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting_holds_complex : rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule064TwoLinearPowersOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex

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

theorem rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.body) rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.result rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "f" = f, env "g" = g at *
  obtain ⟨H1, H2, H4⟩ := hc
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
  refine ⟨⟨hp1.1, ⟨H7, H6⟩, hn5⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, H6⟩, mul_ne_zero (H4) (H1)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H1)⟩, fun _ => hn1, fun _ => hn4⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H6 hn4)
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

theorem rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.conditions rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.body rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c at *
  have h0 := hc.2.1
  by_cases h2 : c = 0
  · exact .of_forall fun y => by simp_all
  · exact (eventually_ne_zero_quadratic a 0 h2 x).mono fun y h => by simpa using h

theorem rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction.conditions rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction.body rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction.result rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn3 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H1
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (H7) ((L.root_ne_zero H5 hn4))
  refine ⟨⟨hp3.1, ⟨H5, H6⟩, hn5⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, fun _ => hn4, fun _ => hn1⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero H5 hn4)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) - c * x ^ 2 + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X2 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(b * x) - c * x ^ 2 + X3 ^ 2) + b * x + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * m + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction_holds_real : rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction_holds_complex : rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.conditions rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.body rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.result rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule095TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion.conditions rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion.body rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion.result rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H5⟩, H3, hp2.1⟩, ⟨mul_ne_zero (H2) (H1), mul_ne_zero (H2) (H1)⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : e * f + -1 * d * g = D1 at *
  generalize eD2 : a + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_real : rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_complex : rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.conditions rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.body rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.result rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H4⟩, hp1.1, H3⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_real : rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_complex : rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  refine ⟨⟨H3, H1, H2⟩, ?_⟩
  ring

theorem rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule041TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluated.conditions rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluated.body rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluated.result rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluated.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluated) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule047TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion.conditions rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion.body rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion.result rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  refine ⟨⟨⟨hp1.1, hn2⟩, hp1.1, hn4⟩, ⟨mul_ne_zero (H2) (H1), mul_ne_zero (H2) (H1)⟩, ?_⟩
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize eD1 : e * f + -1 * d * g = D1 at *
  generalize eD2 : a + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : f + g * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion_holds_real : rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion_holds_complex : rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion.conditions rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion.body rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion.result rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + -1 * 2) (r := P.pow (f + g * x) n * ((f + g * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨hp1.1, hp2.1⟩, H4⟩, ⟨pow_ne_zero _ (H1), pow_ne_zero _ (H1)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : a + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion_holds_real : rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion_holds_complex : rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule058TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule058TwoLinearPowersOverQuadraticBinomialExpansion.conditions rubi01_02_01_04Version4_16Rule058TwoLinearPowersOverQuadraticBinomialExpansion.body rubi01_02_01_04Version4_16Rule058TwoLinearPowersOverQuadraticBinomialExpansion.result rubi01_02_01_04Version4_16Rule058TwoLinearPowersOverQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule058TwoLinearPowersOverQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule058TwoLinearPowersOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨hp1.1, hp2.1⟩, H4⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : a + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule058TwoLinearPowersOverQuadraticBinomialExpansion_holds_real : rubi01_02_01_04Version4_16Rule058TwoLinearPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule058TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule058TwoLinearPowersOverQuadraticBinomialExpansion_holds_complex : rubi01_02_01_04Version4_16Rule058TwoLinearPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule058TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.body) rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.result rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  refine ⟨⟨hp1.1, ⟨H6, H7⟩, hn8⟩, ⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, mul_ne_zero (H2) (H4)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)⟩, fun _ => hn7, fun _ => hn4⟩, ?_⟩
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
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.conditions rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.body rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have h0 := hc.1
  by_cases h2 : c = 0
  · by_cases h1 : b = 0
    · exact .of_forall fun y => by simp_all
    · exact (eventually_ne_zero_linear a h1 x).mono fun y h => by simpa [h2] using h
  · exact eventually_ne_zero_quadratic a b h2 x

theorem rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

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

theorem rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.heads rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.conditions rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.body rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.result rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 2 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 3)⁻¹) 1 (-3) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 3) (r := P.pow (d + e * x) m * ((d + e * x) ^ 3)⁻¹) 1 (-3) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : 2 * m - 1 ≠ 0 := fun h => H3 (by linear_combination h)
  have hn2 : c * g * (2 * m + -1 * 1) ≠ 0 := by
    rw [show c * g * (2 * m + -1 * 1) = c * g * (2 * m - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : I.root (f + g * x) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (a + b * x + c * x ^ 2) 2 * h)
  have hn4 := L.ne_zero_of_root_ne_zero H5 hn3
  have hn5 : f + g * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (f + g * x) 2 * h)
  have hn7 := L.ne_zero_of_root_ne_zero H6 hn6
  have hn8 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨hp3.1, ⟨H5, H6⟩, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, hn2⟩, hn2⟩, fun _ => hn5, fun _ => hn8⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn9 : 2 * m + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) - c * x ^ 2 + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X2 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(b * x) - c * x ^ 2 + X3 ^ 2) + b * x + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * m + -1 * 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction_holds_real : rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction_holds_complex : rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule089LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule089LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.conditions rubi01_02_01_04Version4_16Rule089LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.body rubi01_02_01_04Version4_16Rule089LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.result rubi01_02_01_04Version4_16Rule089LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule089LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule089LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn3 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H1
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (H7) ((L.root_ne_zero H5 hn4))
  refine ⟨⟨hp3.1, ⟨H5, H6⟩, hn5⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, fun _ => hn4, fun _ => hn1⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero H5 hn4)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X2 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * m + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_02_01_04Version4_16Rule089LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_real : rubi01_02_01_04Version4_16Rule089LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule089LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_04Version4_16Rule089LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_complex : rubi01_02_01_04Version4_16Rule089LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule089LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction.conditions rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction.body rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction.result rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b * x + c * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H4)
      (by push_cast; ring) (rfl)
  have hz1 : (d + e * x) ^ (2 * k1) = ((d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d + e * x) ^ (2 * k1) = ((d + e * x) ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜)) (r := P.pow (d + e * x) m * ((d + e * x) ^ k1) ^ 2) 1 (2 * k1) H5 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 2 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹ := hz3
  have hp6 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜) + -1) (r := P.pow (d + e * x) m * (((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹)) 1 (2 * k1 - 1) H5 rfl
      (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := 2 * (k1 : 𝕜)) (r := ((d + e * x) ^ k1) ^ 2) (2 * k1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  have hp9 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹) (2 * k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, and_true]
  refine ⟨⟨⟨H5, H6⟩, ⟨⟨hp5.1, hp1.1⟩, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1, mul_ne_zero (mul_ne_zero (H3) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, hp5.1, mul_ne_zero (mul_ne_zero (H3) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize (a + b * x + c * x ^ 2) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + n + 2 * (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction_holds_real : rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.conditions rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.body rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.result rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H5⟩, H3, hp2.1⟩, ⟨mul_ne_zero (H2) (H1), mul_ne_zero (H2) (H1)⟩, ?_⟩
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : e * f + -1 * d * g = D1 at *
  generalize eD2 : a + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_real : rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_complex : rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.conditions rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.body rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.result rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : c * f ^ 2 + a * g ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H3⟩, ⟨hp1.1, hp2.1⟩, H4⟩, ⟨hn1, hn1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : c * f ^ 2 + a * g ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : a + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion_holds_real : rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion_holds_complex : rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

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

theorem rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion.heads rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule090SqrtLinearOverProductOfLinearAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule090SqrtLinearOverProductOfLinearAndSqrtQuadraticExpansion.conditions rubi01_02_01_04Version4_16Rule090SqrtLinearOverProductOfLinearAndSqrtQuadraticExpansion.body rubi01_02_01_04Version4_16Rule090SqrtLinearOverProductOfLinearAndSqrtQuadraticExpansion.result rubi01_02_01_04Version4_16Rule090SqrtLinearOverProductOfLinearAndSqrtQuadraticExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule090SqrtLinearOverProductOfLinearAndSqrtQuadraticExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule090SqrtLinearOverProductOfLinearAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  have hn1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => H5 (by linear_combination (d + e * x) * h)
  have hn3 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H1
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne_zero H3 hn4))
  have hn6 : d + e * x ≠ 0 := fun h => H5 (by linear_combination I.root (a + b * x + c * x ^ 2) 2 * h)
  have hn7 : (d + e * x) * I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show (d + e * x) * I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne_zero H3 hn4))) (hn6)
  refine ⟨⟨⟨⟨H3, H4⟩, hn5⟩, ⟨H3, H4⟩, hn7⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero H3 hn4)
  have hn8 : d + e * x ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H3
  generalize I.root (f + g * x) 2 = X1 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X2 at *
  obtain rfl : f = -(g * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_01_04Version4_16Rule090SqrtLinearOverProductOfLinearAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_04Version4_16Rule090SqrtLinearOverProductOfLinearAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule090SqrtLinearOverProductOfLinearAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_04Version4_16Rule090SqrtLinearOverProductOfLinearAndSqrtQuadraticExpansion_holds_complex : rubi01_02_01_04Version4_16Rule090SqrtLinearOverProductOfLinearAndSqrtQuadraticExpansion.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule090SqrtLinearOverProductOfLinearAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.body) rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.result rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨H1, H3⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn2, ⟨H4, H5, H6⟩⟩ := hF
  have hn3 : a + c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (f + g * x) 2 ≠ 0 := fun h => H6 (by linear_combination (d + e * x) * h)
  have hn5 : d + e * x ≠ 0 := fun h => H6 (by linear_combination I.root (f + g * x) 2 * h)
  have hn6 : (d + e * x) * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show (d + e * x) * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H4 hn3)) (hn4)) (hn5)
  have hn7 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H4 hn3)) (hn4)
  refine ⟨⟨⟨⟨H5, H4⟩, hn6⟩, ⟨H5, H4⟩, hn7⟩, ⟨pow_ne_zero _ (H3), pow_ne_zero _ (H3)⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H4 hn3)
  have hn8 : d + e * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hs1 := L.root_sq _ H4
  generalize I.root (a + c * x ^ 2) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.conditions rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.body rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c at *
  have h0 := hc.1
  by_cases h2 : c = 0
  · exact .of_forall fun y => by simp_all
  · exact (eventually_ne_zero_quadratic a 0 h2 x).mono fun y h => by simpa using h

theorem rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.heads rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.heads rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_04Version4_16Rule075SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.conditions rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.body rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.result rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  have hn1 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => H5 (by linear_combination (d + e * x) * h)
  have hn3 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H1
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne_zero H3 hn4))
  have hn6 : d + e * x ≠ 0 := fun h => H5 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn7 : (d + e * x) * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show (d + e * x) * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne_zero H3 hn4))) (hn6)
  refine ⟨⟨⟨⟨H3, H4⟩, hn5⟩, ⟨H3, H4⟩, hn7⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero H3 hn4)
  have hn8 : d + e * x ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H3
  generalize I.root (f + g * x) 2 = X1 at *
  generalize I.root (a + c * x ^ 2) 2 = X2 at *
  obtain rfl : f = -(g * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule091SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion.conditions rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion.body rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion.result rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : a * g ^ 2 - b * f * g + c * f ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : c * f ^ 2 + -1 * b * f * g + a * g ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H3⟩, ⟨hp1.1, hp2.1⟩, H4⟩, ⟨hn2, hn2⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : c * f ^ 2 + -1 * b * f * g + a * g ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : a + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion_holds_real : rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion_holds_complex : rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion.HoldsForAllExponents .complex := rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
