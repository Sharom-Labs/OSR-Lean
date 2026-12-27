module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_03.StatedRules001To022
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexArctanDerivative
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Affine-weight inverse tangent recurrences without selection tests
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written reduction only divides by the affine slope and the shifted order. -/
def rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions : CalculusRule := { rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReduction with
  id := "integration.rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:11"
  offCutComplex := []
  conditions := [.ne (.var "e") (.int 0), .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

/-- No additional heads are used. -/
def rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.conditions rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.body rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.result rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions, rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨he, hq⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp3 := L.shift (v := d + e * x) (e := q + 1)
    (r := P.pow (d + e * x) q * (d + e * x)) 1 1 H7 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := q + 1 + -1)
    (r := P.pow (d + e * x) q) 1 0 H7 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.arctan (c * x)) (e := p + -1)
    (r := P.pow (a + b * I.arctan (c * x)) p * (a + b * I.arctan (c * x))⁻¹) 1 (-1) H9 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.arctan (c * x)) (e := p + -1 * 1)
    (r := P.pow (a + b * I.arctan (c * x)) p * (a + b * I.arctan (c * x))⁻¹) 1 (-1) H9 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H8) (by linear_combination h)
  have hn3 : 1 + c ^ 2 * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : e * (q + 1) ≠ 0 := by
    rw [show e * (q + 1) = e * (q + 1) by ring]
    exact mul_ne_zero he hq
  refine ⟨⟨⟨H8, hp6.1⟩, hp3.1, hn3⟩, ⟨⟨⟨⟨hp3.1, H8, H9⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H8 rfl⟩, ?_⟩
  have hn6 : a + b * I.arctan (c * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H8)
  have hn7 : q + 1 ≠ 0 := fun h => hq (by linear_combination h)
  rw [show 1 + c ^ 2 * x ^ 2 = 1 + (c * x) ^ 2 by ring]
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (d + e * x) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + (c * x) ^ 2 = D2 at *
  generalize eD3 : q + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_03Rule011LinearPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_of_laws (.complexWithHeads E) (ArctanDerivativeLaws.complex_with_heads E)⟩


/-- The written reduction only divides by the affine slope and the shifted order. -/
def rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions : CalculusRule := { rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReduction with
  id := "integration.rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:12"
  offCutComplex := []
  conditions := [.ne (.var "e") (.int 0), .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

/-- No additional heads are used. -/
def rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.conditions rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.body rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.result rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions, rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨he, hq⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp3 := L.shift (v := d + e * x) (e := q + 1)
    (r := P.pow (d + e * x) q * (d + e * x)) 1 1 H7 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := q + 1 + -1)
    (r := P.pow (d + e * x) q) 1 0 H7 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + -1)
    (r := P.pow (a + b * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + -1 * 1)
    (r := P.pow (a + b * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  have hc0 : c ≠ 0 := left_ne_zero_of_mul H8
  have hn3 : x ≠ 0 := fun h => H8 (by linear_combination c * h)
  have hn2 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H9) (by
    rw [show 1 + (c * x)⁻¹ ^ 2 = (c ^ 2 * x ^ 2 + 1) * (1 / (c ^ 2 * x ^ 2)) by (field_simp), h,
        zero_mul])
  have hn4 : 1 + c ^ 2 * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn6 : e * (q + 1) ≠ 0 := by
    rw [show e * (q + 1) = e * (q + 1) by ring]
    exact mul_ne_zero he hq
  refine ⟨⟨⟨⟨H8, H9⟩, hp6.1⟩, hp3.1, hn4⟩, ⟨⟨⟨⟨hp3.1, ⟨H8, H9⟩, H10⟩, hn6⟩, hn6⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H9 rfl⟩, ?_⟩
  have hn7 : a + b * I.arctan (c * x)⁻¹ ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hx1 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H9)
  have hn8 : q + 1 ≠ 0 := fun h => hq (by linear_combination h)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize P.pow (d + e * x) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + (c * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : q + 1 = D3 at *
  generalize eD4 : 1 + c ^ 2 * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_03Rule012LinearPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws (.complexWithHeads E) (ArctanDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
