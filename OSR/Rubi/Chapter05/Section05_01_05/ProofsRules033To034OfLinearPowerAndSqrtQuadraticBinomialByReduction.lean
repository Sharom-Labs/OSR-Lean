module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.conditions rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.body rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.result rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * I.fn .arcsin (c * x)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arcsin (c * x)) n * (a + b * I.fn .arcsin (c * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * I.fn .arcsin (c * x)) (e := n + 1 + -1) (r := P.pow (a + b
      * I.fn .arcsin (c * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne_zero (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn1)
  have hn3 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨hp5.1, H7, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H7, hp2.1⟩, (L.root_of_pos _ Hg2).1, hn2⟩,
      (L.root_of_pos _ Hg2).1, hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.arcsin ic H7 hn3 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H7))) (by ring)
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arcsin (c * x)) n * (f + g
      * x) ^ k1) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hn4 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H7)) hn6)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn7 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_real : rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_complex : rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (S : PositiveScaleLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.conditions rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.body
        rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.result rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * I.fn .arcsin (c * x)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arcsin (c * x)) n * (a + b * I.fn .arcsin (c * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * I.fn .arcsin (c * x)) (e := n + 1 + -1) (r := P.pow (a + b
      * I.fn .arcsin (c * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne_zero (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn1)
  have hn3 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨hp5.1, H7, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H7, hp2.1⟩, (L.root_of_pos _ Hg2).1, hn2⟩,
      (L.root_of_pos _ Hg2).1, hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.arcsin ic H7 hn3 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H7))) (by ring)
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arcsin (c * x)) n * (f + g
      * x) ^ k1) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hn4 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H7)) hn6)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn7 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_real : rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .real :=
    rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_complex : rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.conditions rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.body rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.result rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * I.fn .arccos (c * x)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arccos (c * x)) n * (a + b * I.fn .arccos (c * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * I.fn .arccos (c * x)) (e := n + 1 + -1) (r := P.pow (a + b
      * I.fn .arccos (c * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne_zero (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn1)
  have hn3 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨hp5.1, H7, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H7, hp2.1⟩, (L.root_of_pos _ Hg2).1, hn2⟩,
      (L.root_of_pos _ Hg2).1, hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.arccos ic H7 hn3 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H7)))) (by ring)
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arccos (c * x)) n * (f + g
      * x) ^ k1) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hn4 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H7))) hn6)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn7 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arccos (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_real : rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_complex : rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

end

end OSR.Rubi
