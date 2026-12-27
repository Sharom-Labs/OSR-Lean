module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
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
def rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder : CalculusRule := { rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction with
  id := "integration.rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder"
  conditions := rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.conditions.take 2 ++ logInverseOrderConditions }

def rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder.heads : List HeadSemantics := rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I)
    (S : PositiveScaleLaws I P) (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder.conditions rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder.body rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder.result rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction, logInverseOrderConditions, inversePowerOrderCondition, List.take, List.append, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨rfl, Hg1, hOrder, -, -, H4, H5⟩ := hc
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
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FunctionHasDerivativeAt.ln lc H8 rfl,
      fun _ => FunctionHasDerivativeAt.arcsinh ic H9 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq1 : I.root (d + c ^ 2 * d * x ^ 2) 2 = I.root d 2 * I.root (1 + (c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1)) (by ring)
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arcsinh (c * x)) n * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + c ^ 2 * d * x ^ 2) 2 * I.root (1 + (c * x) ^ 2) 2
      * I.root d 2)) hq1 ?_
  have hLogScale : h₀ ≠ 0 := by
    intro hzero
    apply lc.ln_ne _ H8
    rw [hzero, zero_mul]
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn4 : 0 ^ 2 - 4 * d * (c ^ 2 * d) ≠ 0 := by
    rw [show 0 ^ 2 - 4 * d * (c ^ 2 * d) = (-4) * c ^ 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H5)) (pow_ne_zero _
        (L.root_of_pos _ Hg1).2)
  have hn5 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => E.quadratic d 0 (c ^ 2 * d) x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1) hn4
          (by linear_combination d * h)
  have hn6 : 1 + (c * x) ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hx2 : I.root (1 + (c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1) hn6)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn7 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsinh (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize P.pow (a + b * X1) n = X3 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + (c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder.heads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder.heads, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws (InterpretationLaws.realWithHeads E) (QuadraticRadicandNonzeroLaw.realWithHeads E)
      (PositiveScaleLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder.heads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder.heads, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (QuadraticRadicandNonzeroLaw.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E)
        (LogDerivativeLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder.heads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder .complex := .of_off_all_cuts (by decide) rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder_holds_off_all_cuts

/-- The list transcription has the same formula, with the minus sign moved to its coefficient. -/
def rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithoutOrder : CalculusRule := { rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder with
  id := "integration.rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithoutOrder"
  legacyId := rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.legacyId
  priority := rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.priority
  description := rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.description
  provenance := rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.provenance }

def rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithoutOrder.heads : List HeadSemantics := rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder.heads

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithoutOrder_holds_real :
    rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithoutOrder.HoldsForAllExponentsWithHeads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithoutOrder.heads .real :=
  rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder_holds_real

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithoutOrder_holds_complex :
    rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithoutOrder.HoldsForAllExponentsWithHeads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithoutOrder.heads .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder_holds_off_all_cuts

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder_instance :
    LogInversePowerOrderExample .arcsinh rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder := by
  norm_num [LogInversePowerOrderExample, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction, inversePowerOrderCondition, logInverseSampleEnv, logInverseSamplePoint,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_one, logInverseOrderConditions]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithoutOrder_instance :
    LogInversePowerOrderExample .arcsinh rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithoutOrder := rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithoutOrder_instance

end OSR.Rubi
