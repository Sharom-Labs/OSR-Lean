module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_05.StatedRules001To020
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

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions : CalculusRule := { rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy with
  id := "integration.rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:7"
  offCutComplex := []
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions.heads : List HeadSemantics := rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy.heads

theorem rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions_holds_of_laws (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions.conditions rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions.body
        rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions.result rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "p" = p at *
  obtain ⟨H1, hn2⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp3 := L.shift (v := e + f * x) (e := m + 1)
    (r := P.pow (e + f * x) m * (e + f * x)) 1 1 H5 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e + f * x) (e := m + 1 + -1)
    (r := P.pow (e + f * x) m) 1 0 H5 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.arctan (c + d * x)) (e := p + -1)
    (r := P.pow (a + b * I.arctan (c + d * x)) p * (a + b * I.arctan (c + d * x))⁻¹) 1 (-1) H7 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.arctan (c + d * x)) (e := p + -1 * 1)
    (r := P.pow (a + b * I.arctan (c + d * x)) p * (a + b * I.arctan (c + d * x))⁻¹) 1 (-1) H7 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn3 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn2)
  refine ⟨⟨⟨hp3.1, H6, hp6.1⟩, (ac.ne _ H6)⟩, ⟨⟨⟨⟨hp3.1, H6, H7⟩, hn3⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H6 rfl⟩, ?_⟩
  have hn4 : a + I.arctan (c + d * x) * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hx1 : 1 + (c + d * x) ^ 2 ≠ 0 := (ac.ne _ H6)
  have hn5 : m + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.arctan (c + d * x) = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : a + X1 * b = D1 at *
  generalize eD2 : 1 + (c + d * x) ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions.heads rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions.heads, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy.heads], fun E _ => rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions_holds_of_laws
      (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions.heads rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions.heads, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy.heads], fun E _ =>
    rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyWithDenominatorConditions_holds_of_laws (.complexWithHeads E) (ArctanDerivativeLaws.complex_with_heads E)⟩

def rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions : CalculusRule := { rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction with
  id := "integration.rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:8"
  offCutComplex := []
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions.heads : List HeadSemantics := rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction.heads

theorem rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions_holds_of_laws (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions.conditions rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions.body rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions.result rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions, rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "p" = p at *
  obtain ⟨H1, hn4⟩ := hc
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp3 := L.shift (v := e + f * x) (e := m + 1)
    (r := P.pow (e + f * x) m * (e + f * x)) 1 1 H5 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e + f * x) (e := m + 1 + -1)
    (r := P.pow (e + f * x) m) 1 0 H5 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.arctan (c + d * x)⁻¹) (e := p + -1)
    (r := P.pow (a + b * I.arctan (c + d * x)⁻¹) p * (a + b * I.arctan (c + d * x)⁻¹)⁻¹) 1 (-1) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.arctan (c + d * x)⁻¹) (e := p + -1 * 1)
    (r := P.pow (a + b * I.arctan (c + d * x)⁻¹) p * (a + b * I.arctan (c + d * x)⁻¹)⁻¹) 1 (-1) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : c ^ 2 + 2 * c * d * x + d ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H7) (by
    rw [show 1 + (c + d * x)⁻¹ ^ 2 = (c ^ 2 + 2 * c * d * x + d ^ 2 * x ^ 2 + 1) * (1 /
        (c + d * x) ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : 1 + (c + d * x) ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn4)
  refine ⟨⟨⟨hp3.1, ⟨H6, H7⟩, hp6.1⟩, hn3⟩, ⟨⟨⟨⟨hp3.1, ⟨H6, H7⟩, H8⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H7 rfl⟩, ?_⟩
  have hn6 : a + I.arctan (c + d * x)⁻¹ * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hx1 : 1 + (c + d * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H7)
  have hn7 : m + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hr : (1 + (c + d * x)⁻¹ ^ 2)⁻¹ = (c + d * x) ^ 2 * (1 + (c + d * x) ^ 2)⁻¹ :=
    (eq_inv_of_mul_eq_one_left (by field_simp <;> ring)).symm
  simp only [hr]
  generalize I.arctan (c + d * x)⁻¹ = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : a + X1 * b = D1 at *
  generalize eD4 : m + 1 = D4 at *
  generalize c + d * x = D2 at *
  generalize eD5 : 1 + D2 ^ 2 = D5 at *
  field_simp
  subst eD1 eD4 eD5
  ring

theorem rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions.heads rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions.heads, rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction.heads], fun E _ => rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions.heads rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions.heads, rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction.heads], fun E _ =>
    rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionWithDenominatorConditions_holds_of_laws (.complexWithHeads E) (ArctanDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
