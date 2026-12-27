module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
public import OSR.Toolkit.LogInversePowerOrder
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.OffLogLaws

/-! # Logarithmic integration by parts without order bounds. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The raised inverse-function exponent only needs `n + 1 ≠ 0`. -/
def rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder : CalculusRule := { rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction with
  id := "integration.rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder"
  conditions := rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.conditions.take 2 ++ logInverseOrderConditions }

def rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.heads : List HeadSemantics := rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.heads

theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.conditions rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.body rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.result rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder, rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction, logInverseOrderConditions, inversePowerOrderCondition, List.take, List.append, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1, hOrder, -, -, H4, H5⟩ := hc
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

theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.heads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.heads, rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.heads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.heads, rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.heads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder .complex := .of_off_all_cuts (by decide) rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_off_all_cuts

/-- The list transcription has the same formula, with the minus sign moved to its coefficient. -/
def rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder : CalculusRule := { rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder with
  id := "integration.rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder"
  legacyId := rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.legacyId
  priority := rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.priority
  description := rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.description
  provenance := rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.provenance }

def rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder.heads : List HeadSemantics := rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.heads

theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder_holds_real :
    rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder.HoldsForAllExponentsWithHeads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder.heads .real :=
  rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_real

theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder_holds_complex :
    rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder.HoldsForAllExponentsWithHeads rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder.heads .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_off_all_cuts

/-- The raised inverse-function exponent only needs `n + 1 ≠ 0`. -/
def rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder : CalculusRule := { rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction with
  id := "integration.rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder"
  conditions := rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.conditions.take 2 ++ logInverseOrderConditions }

def rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.heads : List HeadSemantics := rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.heads

theorem rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.conditions rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.body rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.result rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder, rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction, logInverseOrderConditions, inversePowerOrderCondition, List.take, List.append, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1, hOrder, -, -, H4, H5⟩ := hc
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

theorem rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.heads rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.heads, rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.heads rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.heads, rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_instance :
    LogInversePowerOrderExample .arcsin rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder := by
  norm_num [LogInversePowerOrderExample, rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder, rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction, inversePowerOrderCondition, logInverseSampleEnv, logInverseSamplePoint,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_one, logInverseOrderConditions]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)

theorem rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder_instance :
    LogInversePowerOrderExample .arcsin rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder := rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_instance

theorem rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder_instance :
    LogInversePowerOrderExample .arccos rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder := by
  norm_num [LogInversePowerOrderExample, rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder, rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction, inversePowerOrderCondition, logInverseSampleEnv, logInverseSamplePoint,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_one, logInverseOrderConditions]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)

end OSR.Rubi
