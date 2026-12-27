module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules076To082OfXPowerAndQuadraticBinomialPowerByReduction
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The rule with the factor `1/f`, which Rubi's rule lacks. -/
def rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Corrected : CalculusRule := {rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01 with
  id := rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.id ++ "Corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f")
      (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add
      (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))
      (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m")
      (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int
      (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m")
      (.int 1))) (.int (-1)))) (.var "I1")))}

theorem rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Corrected_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Corrected.conditions
        rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Corrected.body rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Corrected.result
        rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Corrected.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Corrected) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Corrected, rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = variableC, env "p" = p at *
  obtain ⟨hq1, hq2, Hg1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain rfl : variableM = (-1) * 2 * q - 3 := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := f * x) (e := ((-1) * 2 * q - 3) + 1) (r := P.pow (f * x) ((-1) * 2
      * q - 3) * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * q - 3) + 1 + -1) (r := P.pow (f * x) ((-1)
      * 2 * q - 3)) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -2 * h)
  have hn2 : d * f * (((-1) * 2 * q - 3) + 1) ≠ 0 := by
    rw [show d * f * (((-1) * 2 * q - 3) + 1) = (-2) * d * f * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H2)) (hn1)
  have hn3 : f * (((-1) * 2 * q - 3) + 1) ≠ 0 := by
    rw [show f * (((-1) * 2 * q - 3) + 1) = (-2) * f * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)
  refine ⟨⟨⟨hp1.1, H10⟩, H11, hp6.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H11, H12⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H11 rfl⟩, ?_⟩
  have hx1 : a + b * I.fn .arctanh (variableC * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn6 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hn7 : ((-1) * 2 * q - 3) + 1 ≠ 0 := by
    rw [show ((-1) * 2 * q - 3) + 1 = (-2) * (q + 1) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * q - 3) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(variableC * x) ^ 2 = D2 at *
  generalize eD3 : ((-1) * 2 * q - 3) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Corrected_holds_real :
    rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Corrected.HoldsForAllExponents .real :=
    rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Corrected_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Corrected_holds_complex :
    rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Corrected.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Corrected_holds_of_laws InterpretationLaws.complex .complex

/-- The rule with the factor `1/f`, which Rubi's rule lacks. -/
def rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected : CalculusRule := {rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction with
  id := rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.id ++ "Corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f")
      (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add
      (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))
      (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m")
      (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int
      (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m")
      (.int 1))) (.int (-1)))) (.var "I1")))}

theorem rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected.conditions
        rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected.body rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected.result
        rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected, rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = variableC, env "p" = p at *
  obtain ⟨hq1, hq2, Hg1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain rfl : variableM = (-1) * 2 * q - 3 := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := f * x) (e := ((-1) * 2 * q - 3) + 1) (r := P.pow (f * x) ((-1) * 2
      * q - 3) * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * q - 3) + 1 + -1) (r := P.pow (f * x) ((-1)
      * 2 * q - 3)) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -2 * h)
  have hn2 : d * f * (((-1) * 2 * q - 3) + 1) ≠ 0 := by
    rw [show d * f * (((-1) * 2 * q - 3) + 1) = (-2) * d * f * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H2)) (hn1)
  have hn3 : f * (((-1) * 2 * q - 3) + 1) ≠ 0 := by
    rw [show f * (((-1) * 2 * q - 3) + 1) = (-2) * f * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)
  refine ⟨⟨⟨hp1.1, H10⟩, H11, hp6.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H11, H12⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H11 rfl⟩, ?_⟩
  have hx1 : a + b * I.fn .arctanh (variableC * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn6 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hn7 : ((-1) * 2 * q - 3) + 1 ≠ 0 := by
    rw [show ((-1) * 2 * q - 3) + 1 = (-2) * (q + 1) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * q - 3) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(variableC * x) ^ 2 = D2 at *
  generalize eD3 : ((-1) * 2 * q - 3) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected_holds_real : rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected.HoldsForAllExponents .real :=
    rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected_holds_complex : rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected.HoldsForAllExponents
    .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCorrected_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
