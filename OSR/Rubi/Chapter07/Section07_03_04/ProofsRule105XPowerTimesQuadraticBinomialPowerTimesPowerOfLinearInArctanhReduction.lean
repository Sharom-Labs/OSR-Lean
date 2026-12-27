module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules097To107WithPowersOfXAndQuadraticBinomial
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.conditions rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.body rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.result rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.integrals :=
        by
  refine L.reduction_holds (derivative% rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = variableC, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + 1) (r := x ^ k1
      * x) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) (H3)) (hn1)
  have hn3 : b * variableC * (p + 1) ≠ 0 := by
    rw [show b * variableC * (p + 1) = b * variableC * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H6)) (hn1)
  have hn4 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, H8⟩, H9, hp3.1⟩, ⟨hp8.1, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H9, hp3.1⟩,
      hn2⟩, hn3⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn6 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn7 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_real : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.HoldsForAllExponents .real := rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_complex : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.conditions
        rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.body rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.result
        rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = variableC, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + 1) (r := x ^ k1
      * x) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) (H3)) (hn1)
  have hn3 : b * variableC * (p + 1) ≠ 0 := by
    rw [show b * variableC * (p + 1) = b * variableC * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H6)) (hn1)
  have hn4 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, H8⟩, H9, hp3.1⟩, ⟨hp8.1, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H9, hp3.1⟩,
      hn2⟩, hn3⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn6 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn7 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents
    .real := rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents
    .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.conditions rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.body
        rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.result rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = variableC, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + 1) (r := x ^ k1
      * x) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) (H3)) (hn1)
  have hn3 : b * variableC * (p + 1) ≠ 0 := by
    rw [show b * variableC * (p + 1) = b * variableC * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H6)) (hn1)
  have hn4 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, H8⟩, H9, hp3.1⟩, ⟨hp8.1, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H9, hp3.1⟩,
      hn2⟩, hn3⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn6 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn7 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy_holds_real : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.HoldsForAllExponents .real :=
    rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy_holds_complex : rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy_holds_of_laws InterpretationLaws.complex .complex .complex

end

end OSR.Rubi
