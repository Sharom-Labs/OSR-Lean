module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules083To096WithPowersOfLinearInArccothOrArctanh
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

theorem rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReduction.conditions rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReduction.body rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReduction.result rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = variableC at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := variableM + 1) (r := P.pow (f * x) variableM * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := variableM + 1 + -1) (r := P.pow (f * x) variableM) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn2 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn3 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(variableC ^ 2 * d)) * x ^ 2 = (-1) * d * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (hn2)
  have hn6 : variableM + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn7 : f * (variableM + 2) ≠ 0 := by
    rw [show f * (variableM + 2) = f * (variableM + 2) by ring]
    exact mul_ne_zero (H2) (hn6)
  have hn8 : variableM + 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne_zero H9 hn3)⟩, ⟨H8, H10⟩, H9, (L.root_ne_zero H9 hn3)⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H9⟩,
      H10⟩, hn7⟩, hn7⟩, hn8⟩, fun _ => hn3, fun _ => FunctionHasDerivativeAt.arctanh ic H10 rfl⟩, ?_⟩
  have hx1 : I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H9 hn3)
  have hn9 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hs1 := L.root_sq _ H9
  generalize P.pow (f * x) variableM = X1 at *
  generalize I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = X2 at *
  generalize I.fn .arctanh (variableC * x) = X3 at *
  have hn10 : (-(variableC ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(variableC ^ 2 * x ^ 2) + 1) = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hd_hs1 : (-(variableC ^ 2 * x ^ 2) + 1) ≠ 0 := hn10
  obtain rfl : d = X2 ^ 2 / (-(variableC ^ 2
      * x ^ 2) + 1) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 ^ 2 / (-(variableC ^ 2 * x ^ 2) + 1) + (-(variableC ^ 2 * (X2 ^ 2 / (-(variableC ^ 2
      * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : 1 + -(variableC * x) ^ 2 = D2 at *
  generalize eD3 : variableM + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReduction_holds_real : rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReduction.HoldsForAllExponents .real := rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReduction_holds_complex : rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.conditions
        rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.body rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.result
        rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = variableC at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := variableM + 1) (r := P.pow (f * x) variableM * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := variableM + 1 + -1) (r := P.pow (f * x) variableM) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn2 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn3 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(variableC ^ 2 * d)) * x ^ 2 = (-1) * d * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (hn2)
  have hn6 : variableM + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn7 : f * (variableM + 2) ≠ 0 := by
    rw [show f * (variableM + 2) = f * (variableM + 2) by ring]
    exact mul_ne_zero (H2) (hn6)
  have hn8 : variableM + 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne_zero H9 hn3)⟩, ⟨H8, H10⟩, H9, (L.root_ne_zero H9 hn3)⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H9⟩,
      H10⟩, hn7⟩, hn7⟩, hn8⟩, fun _ => hn3, fun _ => FunctionHasDerivativeAt.arctanh ic H10 rfl⟩, ?_⟩
  have hx1 : I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H9 hn3)
  have hn9 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hs1 := L.root_sq _ H9
  generalize P.pow (f * x) variableM = X1 at *
  generalize I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = X2 at *
  generalize I.fn .arctanh (variableC * x) = X3 at *
  have hn10 : (-(variableC ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(variableC ^ 2 * x ^ 2) + 1) = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hd_hs1 : (-(variableC ^ 2 * x ^ 2) + 1) ≠ 0 := hn10
  obtain rfl : d = X2 ^ 2 / (-(variableC ^ 2
      * x ^ 2) + 1) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 ^ 2 / (-(variableC ^ 2 * x ^ 2) + 1) + (-(variableC ^ 2 * (X2 ^ 2 / (-(variableC ^ 2
      * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : 1 + -(variableC * x) ^ 2 = D2 at *
  generalize eD3 : variableM + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .real
    := rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents
    .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionListCopy.conditions rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionListCopy.body
        rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionListCopy.result rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = variableC at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := variableM + 1) (r := P.pow (f * x) variableM * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := variableM + 1 + -1) (r := P.pow (f * x) variableM) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn2 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn3 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(variableC ^ 2 * d)) * x ^ 2 = (-1) * d * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (hn2)
  have hn6 : variableM + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn7 : f * (variableM + 2) ≠ 0 := by
    rw [show f * (variableM + 2) = f * (variableM + 2) by ring]
    exact mul_ne_zero (H2) (hn6)
  have hn8 : variableM + 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne_zero H9 hn3)⟩, ⟨H8, H10⟩, H9, (L.root_ne_zero H9 hn3)⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H9⟩,
      H10⟩, hn7⟩, hn7⟩, hn8⟩, fun _ => hn3, fun _ => FunctionHasDerivativeAt.arctanh ic H10 rfl⟩, ?_⟩
  have hx1 : I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H9 hn3)
  have hn9 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hs1 := L.root_sq _ H9
  generalize P.pow (f * x) variableM = X1 at *
  generalize I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = X2 at *
  generalize I.fn .arctanh (variableC * x) = X3 at *
  have hn10 : (-(variableC ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(variableC ^ 2 * x ^ 2) + 1) = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hd_hs1 : (-(variableC ^ 2 * x ^ 2) + 1) ≠ 0 := hn10
  obtain rfl : d = X2 ^ 2 / (-(variableC ^ 2
      * x ^ 2) + 1) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 ^ 2 / (-(variableC ^ 2 * x ^ 2) + 1) + (-(variableC ^ 2 * (X2 ^ 2 / (-(variableC ^ 2
      * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : 1 + -(variableC * x) ^ 2 = D2 at *
  generalize eD3 : variableM + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionListCopy_holds_real : rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionListCopy.HoldsForAllExponents .real :=
    rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionListCopy_holds_complex : rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanhReductionListCopy_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
