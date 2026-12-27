module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules083To096WithPowersOfLinearInArccothOrArctanh
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi07_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhUnevaluated_holds_real : rubi07_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi07_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhUnevaluated_holds_complex : rubi07_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi07_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothUnevaluated_holds_real : rubi07_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi07_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothUnevaluated_holds_complex : rubi07_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.conditions rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.body rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.result rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = variableC, env "p" = p at *
  obtain ⟨hq1, Hg1, ⟨k1, rfl⟩, Hg2, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  have hp2 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + -1
      * 1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d))
      * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := variableM + 2) (r := P.pow (f * x) variableM * (f * x) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨⟨H7, hp2.1⟩, H9, hp1.1⟩, ⟨hp3.1, hp2.1⟩, H9, hp1.1⟩, pow_ne_zero _ (H1), ?_⟩
  have hx1 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (f * x) variableM = X2 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X3 at *
  generalize (a + X1 * b) ^ k1 = X4 at *
  generalize eD1 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion_holds_real : rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.HoldsForAllExponents .real := rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion_holds_complex : rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.conditions rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.body rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.result rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = variableC, env "p" = p at *
  obtain ⟨hq1, Hg1, ⟨k1, rfl⟩, Hg2, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hn1 : a + I.fn .arctanh (variableC * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x)⁻¹
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x)⁻¹ = (a + I.fn .arctanh (variableC * x)⁻¹ * b) by ring, ])
  have hp2 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + -1
      * 1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d))
      * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := variableM + 2) (r := P.pow (f * x) variableM * (f * x) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨⟨H7, hp2.1⟩, ⟨H9, H10⟩, hp1.1⟩, ⟨hp3.1, hp2.1⟩, ⟨H9, H10⟩, hp1.1⟩, pow_ne_zero _ (H1),
      ?_⟩
  have hx1 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.fn .arctanh (variableC * x)⁻¹ = X1 at *
  generalize P.pow (f * x) variableM = X2 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X3 at *
  generalize (a + X1 * b) ^ k1 = X4 at *
  generalize eD1 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real : rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.HoldsForAllExponents .real := rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex : rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReductionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReductionCopyFrom07_03_01.conditions
        rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReductionCopyFrom07_03_01.body rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReductionCopyFrom07_03_01.result
        rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReductionCopyFrom07_03_01.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReductionCopyFrom07_03_01) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReductionCopyFrom07_03_01, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = variableC at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := f * x) (e := variableM + 1) (r := P.pow (f * x) variableM * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := variableM + 1 + -1) (r := P.pow (f * x) variableM) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hn1 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x - 1) * ((variableC * x + 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn3 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x + 1) * ((variableC * x - 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn4 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(variableC ^ 2 * d)) * x ^ 2 = (-1) * d * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (hn3)
  have hn7 : variableM + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn8 : f * (variableM + 2) ≠ 0 := by
    rw [show f * (variableM + 2) = f * (variableM + 2) by ring]
    exact mul_ne_zero (H2) (hn7)
  have hn9 : variableM + 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne_zero H9 hn4)⟩, ⟨H8, H10, H11⟩, H9, (L.root_ne_zero H9 hn4)⟩, ⟨⟨⟨⟨⟨⟨hp1.1,
      H9⟩, H10, H11⟩, hn8⟩, hn8⟩, hn9⟩, fun _ => hn4, fun _ => FunctionHasDerivativeAt.arctanh ic H11 rfl⟩, ?_⟩
  have hs1 := L.root_sq _ H9
  refine eq_of_eq_add_mul_sub ((-(P.pow (f * x) variableM * (-a - I.fn .arctanh (variableC * x)⁻¹ * b + b * variableC
      * x))) / (I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 * (variableM + 2) * (variableC * x - 1) * (variableC * x + 1))) hs1 ?_
  have hx1 : I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H9 hn4)
  have hn10 : 1 + -(variableC * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x)⁻¹ ^ 2 = ((variableC * x - 1) * (variableC * x + 1)) / (variableC ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (hn3)) (mul_ne_zero (pow_ne_zero _ H7) (pow_ne_zero _ hn2))
  have hn11 : variableC * x - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn12 : variableC * x + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (f * x) variableM = X1 at *
  generalize I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = X2 at *
  generalize I.fn .arctanh (variableC * x)⁻¹ = X3 at *
  generalize eD1 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D1 at *
  generalize eD2 : 1 + -(variableC * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : variableM + 2 = D3 at *
  generalize eD4 : variableC * x - 1 = D4 at *
  generalize eD5 : variableC * x + 1 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReductionCopyFrom07_03_01.HoldsForAllExponents .real
    := rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReductionCopyFrom07_03_01_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReductionCopyFrom07_03_01.HoldsForAllExponents
    .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReductionCopyFrom07_03_01_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReduction.conditions rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReduction.body
        rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReduction.result rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = variableC at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := f * x) (e := variableM + 1) (r := P.pow (f * x) variableM * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := variableM + 1 + -1) (r := P.pow (f * x) variableM) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hn1 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x - 1) * ((variableC * x + 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn3 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H11) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x + 1) * ((variableC * x - 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn4 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(variableC ^ 2 * d)) * x ^ 2 = (-1) * d * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (hn3)
  have hn7 : variableM + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn8 : f * (variableM + 2) ≠ 0 := by
    rw [show f * (variableM + 2) = f * (variableM + 2) by ring]
    exact mul_ne_zero (H2) (hn7)
  have hn9 : variableM + 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne_zero H9 hn4)⟩, ⟨H8, H10, H11⟩, H9, (L.root_ne_zero H9 hn4)⟩, ⟨⟨⟨⟨⟨⟨hp1.1,
      H9⟩, H10, H11⟩, hn8⟩, hn8⟩, hn9⟩, fun _ => hn4, fun _ => FunctionHasDerivativeAt.arctanh ic H11 rfl⟩, ?_⟩
  have hs1 := L.root_sq _ H9
  refine eq_of_eq_add_mul_sub ((-(P.pow (f * x) variableM * (-a - I.fn .arctanh (variableC * x)⁻¹ * b + b * variableC
      * x))) / (I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 * (variableM + 2) * (variableC * x - 1) * (variableC * x + 1))) hs1 ?_
  have hx1 : I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H9 hn4)
  have hn10 : 1 + -(variableC * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x)⁻¹ ^ 2 = ((variableC * x - 1) * (variableC * x + 1)) / (variableC ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (hn3)) (mul_ne_zero (pow_ne_zero _ H7) (pow_ne_zero _ hn2))
  have hn11 : variableC * x - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn12 : variableC * x + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (f * x) variableM = X1 at *
  generalize I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = X2 at *
  generalize I.fn .arctanh (variableC * x)⁻¹ = X3 at *
  generalize eD1 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D1 at *
  generalize eD2 : 1 + -(variableC * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : variableM + 2 = D3 at *
  generalize eD4 : variableC * x - 1 = D4 at *
  generalize eD5 : variableC * x + 1 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReduction_holds_real : rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReduction.HoldsForAllExponents .real :=
    rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReduction_holds_complex : rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccothReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
