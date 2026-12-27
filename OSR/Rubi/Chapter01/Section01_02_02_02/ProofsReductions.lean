module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm.conditions rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm.body rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm.result rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  obtain rfl : m = 1 - 2 * p := by linear_combination hq1
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d * x) (e := (1 - 2 * p) + -1 * 3) (r := P.pow (d * x) (1 - 2 * p) * ((d * x) ^ 3)⁻¹) 1 (-3) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (b * x ^ 2 + c * x ^ 4) p * (b * x ^ 2 + c * x ^ 4)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * x) (e := (1 - 2 * p) + -1 * 3 + -1) (r := P.pow (d * x) (1 - 2 * p) * ((d * x) ^ 4)⁻¹) 1 (-4) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (b * x ^ 2 + c * x ^ 4) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)⟩, ?_⟩
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination x * h)
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  generalize P.pow (b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize P.pow (d * x) (1 - 2 * p) = X2 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm_holds_real : rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm_holds_complex : rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_02_02Rule002XPowerTimesQuarticPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm.conditions rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm.body rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm.result rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H2)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = (-1) * 4 * p - 5 := by linear_combination hq2
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d * x) (e := ((-1) * 4 * p - 5) + 1) (r := P.pow (d * x) ((-1) * 4 * p - 5) * (d * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -b ^ 2 / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4) p * (-b ^ 2 / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * x) (e := ((-1) * 4 * p - 5) + 1 + -1) (r := P.pow (d * x) ((-1) * 4 * p - 5)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := -b ^ 2 / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination x * h)
  have hn3 : b + 2 * c * x ^ 2 ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = (b + 2 * c * x ^ 2) * ((b + 2 * c * x ^ 2) / (4 * c)) by (field_simp <;> ring), h, zero_mul])
  have hn4 : d * (((-1) * 4 * p - 5) + 3) * (2 * (-b ^ 2 / ((-1) * 4 * c)) + b * x ^ 2) ≠ 0 := by
    rw [show d * (((-1) * 4 * p - 5) + 3) * (2 * (-b ^ 2 / ((-1) * 4 * c)) + b * x ^ 2) = ((-1) * (2 * p + 1) * b * d * (b + 2 * c * x ^ 2)) / (c) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)) (hn2)) (hn3)) (H2)
  have hn5 : 2 * (-b ^ 2 / ((-1) * 4 * c)) * d * (((-1) * 4 * p - 5) + 3) * (p + 1) ≠ 0 := by
    rw [show 2 * (-b ^ 2 / ((-1) * 4 * c)) * d * (((-1) * 4 * p - 5) + 3) * (p + 1) = ((-1) * d * (p + 1) * (2 * p + 1) * b ^ 2) / (c) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H4)) (H3)) (pow_ne_zero _ H1)) (H2)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hn4⟩, ⟨hp1.1, hp2.1⟩, hn5⟩, ?_⟩
  have hn6 : ((-1) * 4 * p - 5) + 3 ≠ 0 := by
    rw [show ((-1) * 4 * p - 5) + 3 = (-2) * (2 * p + 1) by ring]
    exact mul_ne_zero (by norm_num) (H3)
  have hn7 : 2 * (-b ^ 2 / ((-1) * 4 * c)) + b * x ^ 2 ≠ 0 := by
    rw [show 2 * (-b ^ 2 / ((-1) * 4 * c)) + b * x ^ 2 = (b * (b + 2 * c * x ^ 2)) / (2 * c) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (H1) (hn3)) (mul_ne_zero (by norm_num) (H2))
  generalize P.pow (-b ^ 2 / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize P.pow (d * x) ((-1) * 4 * p - 5) = X2 at *
  generalize eD1 : ((-1) * 4 * p - 5) + 3 = D1 at *
  generalize eD2 : 2 * (-b ^ 2 / ((-1) * 4 * c)) + b * x ^ 2 = D2 at *
  generalize eD3 : p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm_holds_real : rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm_holds_complex : rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_02_02Version4_16Rule003XPowerTimesQuarticTrinomialPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion.body rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion.result rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  simp only [show (b ^ 2 + -1 * 4 * a * c : 𝕜) = b ^ 2 + -4 * a * c from by ring]
  have hn1 := L.ne_zero_of_root_ne_zero H4 H5
  refine ⟨⟨⟨H4, H5⟩, H1, H4, H5⟩, ⟨⟨⟨H1, mul_ne_zero (by norm_num) (H3)⟩, mul_ne_zero (by norm_num) (H3)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.root (b ^ 2 + -4 * a * c) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_02Rule036XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion.body rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion.result rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H4 H5
  refine ⟨⟨⟨H4, H5⟩, ⟨H1, H2⟩, H4, H5⟩, ⟨⟨⟨⟨H1, H2⟩, H3⟩, ⟨H1, H2⟩, H3⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.root (c * a⁻¹) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_02Rule035XSquaredOverSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
