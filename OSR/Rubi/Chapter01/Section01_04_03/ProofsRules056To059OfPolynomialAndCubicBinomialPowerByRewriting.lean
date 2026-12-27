module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules033To059
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.conditions rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.body rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.result rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "q" = q, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨-, ⟨k, rfl⟩, -, -, -, -, -, hc0, hd, -⟩ := hc
  obtain ⟨⟨⟨hm, hX⟩, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h2
  have h5 : c ^ 2 + -1 * c * d * x + d ^ 2 * x ^ 2 ≠ 0 := by
    by_cases hx : x = 0
    · subst hx
      simpa using hc0
    · by_cases h : 2 * c + -(d * x) = 0
      · have h8 : c = d * x * 2⁻¹ := by linear_combination 2⁻¹ * h
        have h9 : c ^ 2 + -1 * c * d * x + d ^ 2 * x ^ 2 = 3 * 4⁻¹ * (d * x) ^ 2 := by rw [h8]; ring
        rw [h9]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hd hx))
      · have h6 := (L.root_of_pos _ (L.one_add_pos _ (L.lt_mul _ _ (L.lt_ofNat 3)
          (L.lt_mul _ _ (L.mul_self_pos _ (mul_ne_zero hd hx))
            (L.lt_inv _ (L.mul_self_pos _ h)))))).2
        refine fun h9 => h6 ?_
        generalize eA : 2 * c + -(d * x) = A at *
        field_simp
        rw [← eA]
        linear_combination 4 * h9
  have e1 : c ^ 3 + d ^ 3 * x ^ 3 = (c + d * x) * (c ^ 2 + -1 * c * d * x + d ^ 2
      * x ^ 2) := by ring
  rw [e1]
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero h4 h5) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  have h7 := zpow_ne_zero k h5
  rw [p1.2, p2.2, p3.2, mul_zpow]
  refine ⟨⟨⟨p1.1, h3⟩, ⟨hm, hX⟩, p2.1, h7⟩, ?_⟩
  generalize (c ^ 2 + -1 * c * d * x + d ^ 2 * x ^ 2) ^ k = B at *
  field_simp

theorem rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.heads rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.denominator],
      fun E _ => rubi01_04_03Rule056XPowerTimesPolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting_holds_of_laws (LogarithmLaws.realWithHeads E)⟩

theorem rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.conditions rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.body rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.result rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "q" = q, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, ⟨k, rfl⟩, -, -, -, hc0, hd, -⟩ := hc
  obtain ⟨⟨hX, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h2
  have h5 : c ^ 2 + -1 * c * d * x + d ^ 2 * x ^ 2 ≠ 0 := by
    by_cases hx : x = 0
    · subst hx
      simpa using hc0
    · by_cases h : 2 * c + -(d * x) = 0
      · have h8 : c = d * x * 2⁻¹ := by linear_combination 2⁻¹ * h
        have h9 : c ^ 2 + -1 * c * d * x + d ^ 2 * x ^ 2 = 3 * 4⁻¹ * (d * x) ^ 2 := by rw [h8]; ring
        rw [h9]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hd hx))
      · have h6 := (L.root_of_pos _ (L.one_add_pos _ (L.lt_mul _ _ (L.lt_ofNat 3)
          (L.lt_mul _ _ (L.mul_self_pos _ (mul_ne_zero hd hx))
            (L.lt_inv _ (L.mul_self_pos _ h)))))).2
        refine fun h9 => h6 ?_
        generalize eA : 2 * c + -(d * x) = A at *
        field_simp
        rw [← eA]
        linear_combination 4 * h9
  have e1 : c ^ 3 + d ^ 3 * x ^ 3 = (c + d * x) * (c ^ 2 + -1 * c * d * x + d ^ 2
      * x ^ 2) := by ring
  rw [e1]
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero h4 h5) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  have h7 := zpow_ne_zero k h5
  rw [p1.2, p2.2, p3.2, mul_zpow]
  refine ⟨⟨⟨p1.1, h3⟩, hX, p2.1, h7⟩, ?_⟩
  generalize (c ^ 2 + -1 * c * d * x + d ^ 2 * x ^ 2) ^ k = B at *
  field_simp

theorem rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.heads rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.denominator],
      fun E _ => rubi01_04_03Rule057PolynomialTimesLinearPowerTimesCubicBinomialPowerRewriting_holds_of_laws (LogarithmLaws.realWithHeads E)⟩

theorem rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_excluded_points_isolated [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.conditions rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.body rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨-, -, -, -, -, -, -, -, -, hd, -⟩ := hc
  filter_upwards [eventually_ne_zero_linear c (b := -1 * d)
    (mul_ne_zero (neg_ne_zero.2 one_ne_zero) hd) x] with y hy using hy

theorem rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.conditions
      (undefinedAtZerosOf rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.body rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.excluded) rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.result rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨-, hq, ⟨k, rfl⟩, -, -, -, -, -, hc0, hd, -⟩ := hc
  obtain ⟨⟨⟨⟨hm, hX⟩, h2⟩, h3⟩, h4⟩ := hN.self_of_nhds
  have h5 := L.pow.ne_zero _ _ h2
  have e1 : c ^ 3 + -1 * d ^ 3 * x ^ 3 = c * ((c + -1 * d * x) * (c + d * x + e * x ^ 2)) := by
    linear_combination (c * x ^ 2 - d * x ^ 3) * hq
  rw [e1]
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero hc0 (mul_ne_zero h4 h5)) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hc0 rfl rfl
  have h7 := zpow_ne_zero k h4
  have h8 := zpow_ne_zero k hc0
  rw [p1.2, p2.2, p3.2, p4.2, mul_zpow, mul_zpow]
  refine ⟨⟨⟨p1.1, h3⟩, ⟨hm, hX⟩, p3.1, h7⟩, ⟨p4.1, h8⟩, ?_⟩
  generalize (c + -1 * d * x) ^ k = B at *
  generalize c ^ k = C at *
  field_simp

theorem rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.heads rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.denominator], fun E _ =>
    ⟨rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_excluded_points_isolated (PolynomialLawsNearPoint.realWithHeads E),
      rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.heads rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.denominator], fun E _ =>
    ⟨rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_excluded_points_isolated (PolynomialLawsNearPoint.complexWithHeads E),
      rubi01_04_03Rule058XPowerTimesPolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)⟩⟩

theorem rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_excluded_points_isolated [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.conditions rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.body rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨-, -, -, -, -, -, -, hd, -⟩ := hc
  filter_upwards [eventually_ne_zero_linear c (b := -1 * d)
    (mul_ne_zero (neg_ne_zero.2 one_ne_zero) hd) x] with y hy using hy

theorem rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.conditions
      (undefinedAtZerosOf rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.body rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.excluded) rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.result rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨-, hq, ⟨k, rfl⟩, -, -, -, hc0, hd, -⟩ := hc
  obtain ⟨⟨⟨hX, h2⟩, h3⟩, h4⟩ := hN.self_of_nhds
  have h5 := L.pow.ne_zero _ _ h2
  have e1 : c ^ 3 + -1 * d ^ 3 * x ^ 3 = c * ((c + -1 * d * x) * (c + d * x + e * x ^ 2)) := by
    linear_combination (c * x ^ 2 - d * x ^ 3) * hq
  rw [e1]
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero hc0 (mul_ne_zero h4 h5)) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hc0 rfl rfl
  have h7 := zpow_ne_zero k h4
  have h8 := zpow_ne_zero k hc0
  rw [p1.2, p2.2, p3.2, p4.2, mul_zpow, mul_zpow]
  refine ⟨⟨⟨p1.1, h3⟩, hX, p3.1, h7⟩, ⟨p4.1, h8⟩, ?_⟩
  generalize (c + -1 * d * x) ^ k = B at *
  generalize c ^ k = C at *
  field_simp

theorem rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.heads rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.denominator], fun E _ =>
    ⟨rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_excluded_points_isolated (PolynomialLawsNearPoint.realWithHeads E),
      rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.heads rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.denominator], fun E _ =>
    ⟨rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_excluded_points_isolated (PolynomialLawsNearPoint.complexWithHeads E),
      rubi01_04_03Rule059PolynomialTimesQuadraticPowerTimesCubicBinomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)⟩⟩

end

end OSR.Rubi
