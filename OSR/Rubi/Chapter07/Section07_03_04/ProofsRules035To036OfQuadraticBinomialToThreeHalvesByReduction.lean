module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules030To044WithPowersOfQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

/-! Substitutions with a factor that changes sign -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction.conditions rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction.body rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction.result rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := 3
      * 2⁻¹) (r := I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arctanh (variableC * x)) p * ((a + b * I.fn .arctanh (variableC
      * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1 * 2) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * ((a + b * I.fn .arctanh (variableC * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H8 ⊢
  have hn1 : variableC * d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show variableC * d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = variableC * d * I.root (d + (-(variableC ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H3)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))
  have hn2 : d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = d * I.root (d + (-(variableC ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))
  refine ⟨⟨⟨H5, hp5.1⟩, Or.inr hp1.1, H8⟩, ⟨⟨⟨⟨H5, hp2.1⟩, hr1, hn1⟩, ⟨H5, H6⟩, hr1, hn2⟩,
      ⟨fun _ => FunctionHasDerivativeAt.arctanh ic H5 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H5 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩, ?_⟩
  have hx1 : I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx2 : a + b * I.fn .arctanh (variableC * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H5)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn4 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H5)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn5 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (hn4)
  have hx3 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(variableC * x) ^ 2 = D2 at *
  generalize eD3 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction_holds_real : rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .real := rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction_holds_complex : rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction.conditions rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction.body rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction.result rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8, H9⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := 3
      * 2⁻¹) (r := I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 H8
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * (a + b * I.fn .arctanh (variableC * x)⁻¹)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arctanh (variableC * x)⁻¹) p * ((a + b * I.fn .arctanh (variableC
      * x)⁻¹) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * (a + b * I.fn .arctanh (variableC * x)⁻¹)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1 * 2) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * ((a + b * I.fn .arctanh (variableC * x)⁻¹) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H9 ⊢
  have hn1 : variableC * d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show variableC * d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = variableC * d * I.root (d + (-(variableC ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H3)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  have hn2 : d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = d * I.root (d + (-(variableC ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  refine ⟨⟨⟨⟨H5, H6⟩, hp5.1⟩, Or.inr hp1.1, H9⟩, ⟨⟨⟨⟨⟨H5, H6⟩, hp2.1⟩, hr1, hn1⟩, ⟨⟨H5, H6⟩, H7⟩,
      hr1, hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl, fun _ => (L.pow.ne_zero _ _ H8)⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => H5 (by linear_combination variableC * h)
  have hx1 : I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : a + b * I.fn .arctanh (variableC * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x - 1) * ((variableC * x + 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x + 1) * ((variableC * x - 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn6 : 1 + -(variableC * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x)⁻¹ ^ 2 = ((variableC * x - 1) * (variableC * x + 1)) / (variableC ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn4) (hn5)) (mul_ne_zero (pow_ne_zero _ H2) (pow_ne_zero _ hn3))
  have hx3 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.fn .arctanh (variableC * x)⁻¹ = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(variableC * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction_holds_real : rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .real := rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction_holds_complex : rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
