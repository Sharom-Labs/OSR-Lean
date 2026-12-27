module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules028To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules038To065OfQuadraticBinomialPower
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: results without an integral -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03.conditions rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03.body rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03.result rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hp1 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_one])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : p + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  refine ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero H2) hn2) H3⟩, ?_⟩
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  field_simp
  linear_combination X1 * hq1

theorem rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03_holds_real : rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03.HoldsForAllExponents .real := (rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03_holds_complex : rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_02_09Rule036TwoLinearsTimesQuadraticBinomialPowerClosedFormCopyFrom01_02_01_03_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.conditions rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.body rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.result rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  have hn1 : e * g ≠ 0 := by
    rw [show e * g = e * g by ring]
    exact mul_ne_zero (H1) (H2)
  obtain rfl : a = -(c * d * f) / (e * g) := (eq_div_iff (hn1)).2 (by linear_combination hq2)
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3) * (d + e * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -(c * d * f) / (e * g) + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d * f) / (e * g) + c * x ^ 2) p * (-(c * d * f) / (e * g) + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1 + -1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3)) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := -(c * d * f) / (e * g) + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d * f) / (e * g) + c * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : d * g - e * f ≠ 0 := fun h => H4 (by linear_combination h)
  have hn3 : c ≠ 0 := fun h => H3 (by
    rw [show -(c * d * f) / (e * g) = c * (-(d * f) / (e * g)) by (field_simp <;> ring), h, zero_mul])
  have hn4 : d ≠ 0 := fun h => H3 (by
    rw [show -(c * d * f) / (e * g) = d * (-(c * f) / (e * g)) by (field_simp <;> ring), h, zero_mul])
  have hn5 : 2 * (p + 1) * (c * d ^ 2 + -(c * d * f) / (e * g) * e ^ 2) ≠ 0 := by
    rw [show 2 * (p + 1) * (c * d ^ 2 + -(c * d * f) / (e * g) * e ^ 2) = (2 * (d * g - e * f) * c * d * (p + 1)) / (g) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (hn4)) (H5)) (H2)
  refine ⟨⟨⟨hp1.1, hp2.1⟩, hn5⟩, ?_⟩
  have hn6 : c * d ^ 2 + -(c * d * f) / (e * g) * e ^ 2 ≠ 0 := by
    rw [show c * d ^ 2 + -(c * d * f) / (e * g) * e ^ 2 = (c * d * (d * g - e * f)) / (g) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (hn3) (hn4)) (hn2)) (H2)
  generalize P.pow (-(c * d * f) / (e * g) + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -(c * d * f) / (e * g) * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real := (rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_02_09Rule040LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi
