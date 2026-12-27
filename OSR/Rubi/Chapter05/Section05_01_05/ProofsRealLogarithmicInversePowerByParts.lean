module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
import Mathlib.Data.String.Basic
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogInversePowerOrder
import OSR.Toolkit.ReductionScale

/-! # Real logarithmic reductions without selection tests -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A constant logarithmic weight needs no slope or exponent test over ℝ. -/
def rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions : CalculusRule := { rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction with
  id := "integration.rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:41"
  offCutComplex := []
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "d") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

def rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions.heads : List HeadSemantics := []

private theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions.conditions rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions.body rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions.result rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions, rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1, hOrder, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11, H12⟩ := hF
  obtain ⟨hp2, hp4⟩ := raised_inverse_power L H10
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4]
  have hn2 : n + 1 ≠ 0 := hOrder
  have hn3 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.2.1) H5 (by ring)
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FunctionHasDerivativeAt.ln lc H8 rfl,
      fun _ => FunctionHasDerivativeAt.arcsin ic H9 hn4 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9))) (by ring)
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arcsin (c * x)) n * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hLogScale : h₀ ≠ 0 := by
    intro hzero
    apply lc.ln_ne _ H8
    rw [hzero, zero_mul]
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx2 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9)) hn7)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize P.pow (a + b * X1) n = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions.heads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions.heads], fun E _ =>
    rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- A constant logarithmic weight needs no slope or exponent test over ℝ. -/
def rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions : CalculusRule := { rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction with
  id := "integration.rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:30"
  offCutComplex := []
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "d") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

def rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions.heads : List HeadSemantics := []

private theorem rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions.conditions rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions.body rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions.result rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions, rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1, hOrder, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11, H12⟩ := hF
  obtain ⟨hp2, hp4⟩ := raised_inverse_power L H10
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4]
  have hn2 : n + 1 ≠ 0 := hOrder
  have hn3 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.2.1) H5 (by ring)
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FunctionHasDerivativeAt.ln lc H8 rfl,
      fun _ => FunctionHasDerivativeAt.arccos ic H9 hn4 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H9)))) (by ring)
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arccos (c * x)) n * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hLogScale : h₀ ≠ 0 := by
    intro hzero
    apply lc.ln_ne _ H8
    rw [hzero, zero_mul]
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx2 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H9))) hn7)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arccos (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize P.pow (a + b * X1) n = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions.heads rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions.heads], fun E _ =>
    rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- The list transcription writes the minus sign inside the integral coefficient. -/
def rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithRealDenominatorConditions : CalculusRule := { rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions with
  id := "integration.rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithRealDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:29"
  priority := rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.priority
  description := rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.description
  provenance := rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.provenance
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "d") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

def rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithRealDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithRealDenominatorConditions_holds_real :
    rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithRealDenominatorConditions.HoldsForAllExponentsWithHeads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithRealDenominatorConditions.heads .real :=
  rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithRealDenominatorConditions_holds_real

end OSR.Rubi
