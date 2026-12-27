module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules028To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules038To065OfQuadraticBinomialPower
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules066To090WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: reductions of the release list -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_09Rule056LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule056LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.conditions rubi01_01_02_09Rule056LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.body rubi01_01_02_09Rule056LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.result rubi01_01_02_09Rule056LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule056LinearPowerTimesQuadraticBinomialPowerOverLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule056LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, hq2, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : n = (-1) * 2 * p - 1 := by linear_combination hq2
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := ((-1) * 2 * p - 1) + -1) (r := P.pow (f + g * x) ((-1) * 2 * p - 1) * (f + g * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := f + g * x) (e := ((-1) * 2 * p - 1) + -1 * 1) (r := P.pow (f + g * x) ((-1) * 2 * p - 1) * (f + g * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : 2 * (-(c * d ^ 2) / e ^ 2) * e * p * (d + e * x) ≠ 0 := by
    rw [show 2 * (-(c * d ^ 2) / e ^ 2) * e * p * (d + e * x) = ((-2) * c * p * d ^ 2 * (d + e * x)) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H3)) (pow_ne_zero _ H1)) (H6)) (H2)
  refine ⟨⟨hp4.1, H5⟩, ⟨⟨⟨H4, hp1.1⟩, hn3⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (H3)⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X1 at *
  generalize P.pow (f + g * x) ((-1) * 2 * p - 1) = X2 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_09Rule056LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_real : rubi01_01_02_09Rule056LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule056LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule056LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_complex : rubi01_01_02_09Rule056LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule056LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule067TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule067TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule067TwoLinearPowersTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule067TwoLinearPowersTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule067TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule067TwoLinearPowersTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule067TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : c * (p + 1) ≠ 0 := by
    rw [show c * (p + 1) = c * (p + 1) by ring]
    exact mul_ne_zero (hn2) (H2)
  refine ⟨⟨⟨hp1.1, hp6.1⟩, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H4⟩, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : p + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_09Rule067TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule067TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule067TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule067TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule067TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule067TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule007TwoLinearPowersTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule007TwoLinearPowersTimesQuadraticBinomialReduction.conditions rubi01_01_02_09Rule007TwoLinearPowersTimesQuadraticBinomialReduction.body rubi01_01_02_09Rule007TwoLinearPowersTimesQuadraticBinomialReduction.result rubi01_01_02_09Rule007TwoLinearPowersTimesQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule007TwoLinearPowersTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule007TwoLinearPowersTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨rfl, hq1, H1, H2, H3⟩ := hc
  obtain rfl : c = -(d * e) / f := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := -(d * e) / f + d * x) (e := m + 1) (r := P.pow (-(d * e) / f + d * x) m * (-(d * e) / f + d * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := e + f * x) (e := m + 1) (r := P.pow (e + f * x) m * (e + f * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(d * e) / f + d * x) (e := m + 1 + -1) (r := P.pow (-(d * e) / f + d * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := e + f * x) (e := m + 1 + -1) (r := P.pow (e + f * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show -(d * e) / f + d * x = d * ((-e + f * x) / f) by (field_simp <;> ring), h, zero_mul])
  have hn2 : 2 * (-(d * e) / f) * d * e * f * (m + 1) ≠ 0 := by
    rw [show 2 * (-(d * e) / f) * d * e * f * (m + 1) = (-2) * (m + 1) * d ^ 2 * e ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (pow_ne_zero _ hn1)) (pow_ne_zero _ H1)
  refine ⟨⟨hp1.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  generalize P.pow (-(d * e) / f + d * x) m = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_09Rule007TwoLinearPowersTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_09Rule007TwoLinearPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule007TwoLinearPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule007TwoLinearPowersTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_09Rule007TwoLinearPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule007TwoLinearPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting.conditions rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting.body rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting.result rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨⟨H1, H2⟩, H3⟩, hp1.1⟩, ?_⟩
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hx1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_real : rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting.HoldsForAllExponents .real := rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_complex : rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule057LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule057LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.conditions rubi01_01_02_09Rule057LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.body rubi01_01_02_09Rule057LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.result rubi01_01_02_09Rule057LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule057LinearPowerTimesQuadraticBinomialPowerOverLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule057LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := f + g * x) (e := n + -1 * 1 + -1) (r := P.pow (f + g * x) n * ((f + g * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := n + -1 * 2) (r := P.pow (f + g * x) n * ((f + g * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : 2 * c * d * p * (d + e * x) ≠ 0 := by
    rw [show 2 * c * d * p * (d + e * x) = 2 * c * d * p * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H1)) (H3)) (H6)
  refine ⟨⟨hp5.1, H5⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (pow_ne_zero _ (H2))) (H3)⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_09Rule057LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_real : rubi01_01_02_09Rule057LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule057LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule057LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_complex : rubi01_01_02_09Rule057LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule057LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule069TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule069TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule069TwoLinearPowersTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule069TwoLinearPowersTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule069TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule069TwoLinearPowersTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule069TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : n + p + 1 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : c * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show c * ((-p) + -1 * n + -1 * 1) = (-1) * c * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  have hn5 : e * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show e * ((-p) + -1 * n + -1 * 1) = (-1) * e * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn3)
  refine ⟨⟨⟨H3, hp6.1⟩, H5⟩, ⟨⟨⟨⟨hp1.1, H4⟩, hp2.1⟩, hn4⟩, hn5⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn6 : (-p) + -1 * n + -1 * 1 ≠ 0 := fun h => hn3 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : (-p) + -1 * n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_09Rule069TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule069TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule069TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule069TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule069TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule069TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule032LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule032LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule032LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule032LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule032LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule032LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule032LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : c ≠ 0 := fun h => H2 (by
    rw [show -(c * d ^ 2) / e ^ 2 = c * (-d ^ 2 / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : d ≠ 0 := fun h => H2 (by
    rw [show -(c * d ^ 2) / e ^ 2 = d * (-(c * d) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn4 : 2 * c * d * (p + 1) ≠ 0 := by
    rw [show 2 * c * d * (p + 1) = 2 * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (H3)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H4, hp1.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_09Rule032LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule032LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule032LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule032LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule032LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule032LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule048LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule048LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule048LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule048LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule048LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule048LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule048LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H4, hp1.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (H3)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (H3)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_09Rule048LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule048LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule048LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule048LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule048LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule048LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.body) rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.result rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "f" = f, env "g" = g at *
  obtain ⟨H1, H3, H4⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn3, ⟨⟨H5, H6⟩, H7, H8⟩⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H7 H8
  have hp1 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn4 : a + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H6 hn4)) (H8)
  refine ⟨⟨hp2.1, ⟨H7, H6⟩, hn5⟩, ⟨⟨⟨⟨⟨H5, H7⟩, H6⟩, mul_ne_zero (H3) (H4)⟩, mul_ne_zero (H3) (H4)⟩, fun _ => hn1, fun _ => hn4⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H6 hn4)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (a + c * x ^ 2) 2 = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  obtain rfl : a = -(c * x ^ 2) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X3 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(c * x ^ 2) + X2 ^ 2) + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * m + 3 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.conditions rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.body rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c at *
  have h0 := hc.1
  by_cases h2 : c = 0
  · exact .of_forall fun y => by simp_all
  · exact (eventually_ne_zero_quadratic a 0 h2 x).mono fun y h => by simpa using h

theorem rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads], fun E _ => ⟨rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction.heads], fun E _ => ⟨rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm.conditions rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm.body rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm.result rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨rfl, hq1, hq2, H1, H2⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := m + 1) (r := P.pow (c + d * x) m * (c + d * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hp2 := L.shift (v := e + f * x) (e := m + 1) (r := P.pow (e + f * x) m * (e + f * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hp3 := L.shift (v := c + d * x) (e := m + 1 + -1) (r := P.pow (c + d * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hp4 := L.shift (v := e + f * x) (e := m + 1 + -1) (r := P.pow (e + f * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero H1 H2⟩, ?_⟩
  generalize P.pow (c + d * x) m = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  field_simp
  linear_combination X1 * X2 * a * x * (m + 2) * hq1 - X1 * X2 * x ^ 2 * hq2

theorem rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm_holds_real : rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm.HoldsForAllExponents .real := (rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm_holds_complex : rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = 1 - p := by linear_combination hq2
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 2) (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 2 + -1) (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 1) (r := P.pow (d + e * x) (1 - p) * (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : c * g * (n + 1) * (e * f + d * g) ≠ 0 := by
    rw [show c * g * (n + 1) * (e * f + d * g) = (n + 1) * c * g * (d * g + e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (hn2)) (H2)) (H4)
  have hn4 : g * (n + 1) * (e * f + d * g) ≠ 0 := by
    rw [show g * (n + 1) * (e * f + d * g) = (n + 1) * g * (d * g + e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (H4)
  refine ⟨⟨⟨hp7.1, hp2.1⟩, H7⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn5 : e * f + d * g ≠ 0 := fun h => H4 (by linear_combination h)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize P.pow (d + e * x) (1 - p) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : e * f + d * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule073TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.body) rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.result rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨H1, H3⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn2, ⟨H4, H5, H6⟩⟩ := hF
  have hn3 : a + c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (f + g * x) 2 ≠ 0 := fun h => H6 (by linear_combination (d + e * x) * h)
  have hn5 : d + e * x ≠ 0 := fun h => H6 (by linear_combination I.root (f + g * x) 2 * h)
  have hn6 : (d + e * x) * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show (d + e * x) * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H4 hn3)) (hn4)) (hn5)
  have hn7 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H4 hn3)) (hn4)
  refine ⟨⟨⟨⟨H5, H4⟩, hn6⟩, ⟨H5, H4⟩, hn7⟩, ⟨pow_ne_zero _ (H3), pow_ne_zero _ (H3)⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H4 hn3)
  have hn8 : d + e * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hs1 := L.root_sq _ H4
  generalize I.root (a + c * x ^ 2) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.conditions rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.body rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c at *
  have h0 := hc.1
  by_cases h2 : c = 0
  · exact .of_forall fun y => by simp_all
  · exact (eventually_ne_zero_quadratic a 0 h2 x).mono fun y h => by simpa using h

theorem rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.heads rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.heads], fun E _ => ⟨rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.heads rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion.heads], fun E _ => ⟨rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_01_02_09Rule092SqrtQuadraticBinomialOverProductOfLinearAndSqrtLinearExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_01_02_09Rule106SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule106SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.conditions rubi01_01_02_09Rule106SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.body rubi01_01_02_09Rule106SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.result rubi01_01_02_09Rule106SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_09Rule106SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_09Rule106SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  have hn1 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => H5 (by linear_combination (d + e * x) * h)
  have hn3 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H1
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne_zero H3 hn4))
  have hn6 : d + e * x ≠ 0 := fun h => H5 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn7 : (d + e * x) * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show (d + e * x) * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne_zero H3 hn4))) (hn6)
  refine ⟨⟨⟨⟨H3, H4⟩, hn5⟩, ⟨H3, H4⟩, hn7⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero H3 hn4)
  have hn8 : d + e * x ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H3
  generalize I.root (f + g * x) 2 = X1 at *
  generalize I.root (a + c * x ^ 2) 2 = X2 at *
  obtain rfl : f = -(g * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_09Rule106SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_09Rule106SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_09Rule106SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_09Rule106SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_09Rule106SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule106SqrtLinearOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_09Rule009TwoSqrtsOfLinearOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule009TwoSqrtsOfLinearOverQuadraticBinomialExpansion.conditions rubi01_01_02_09Rule009TwoSqrtsOfLinearOverQuadraticBinomialExpansion.body rubi01_01_02_09Rule009TwoSqrtsOfLinearOverQuadraticBinomialExpansion.result rubi01_01_02_09Rule009TwoSqrtsOfLinearOverQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_09Rule009TwoSqrtsOfLinearOverQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_09Rule009TwoSqrtsOfLinearOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hn1 : c + d * x ≠ 0 := by
    by_cases hg : d = 0
    · simpa [hg] using H1
    · exact fun h => E.quadratic c d 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn2 : e + f * x ≠ 0 := by
    by_cases hg : f = 0
    · simpa [hg] using H2
    · exact fun h => E.quadratic e f 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
        (by simpa using hg) (by linear_combination 1 * h)
  have hx1 : I.root (c + d * x) 2 ≠ 0 := L.root_ne_zero H4 hn1
  have hx2 : I.root (e + f * x) 2 ≠ 0 := L.root_ne_zero H5 hn2
  refine ⟨⟨⟨⟨H4, H5⟩, mul_ne_zero hx1 hx2⟩, ⟨H4, H5⟩, mul_ne_zero (mul_ne_zero hx1 hx2) H6⟩, ⟨H3, H3⟩, ?_⟩
  have hs1 := L.root_sq _ H4
  have hs2 := L.root_sq _ H5
  generalize I.root (c + d * x) 2 = X1 at *
  generalize I.root (e + f * x) 2 = X2 at *
  have key : b * (X1 ^ 2 * X2 ^ 2) = d * f * (a + b * x ^ 2) + (b * c * e - a * d * f) := by
    linear_combination b * X2 ^ 2 * hs1 + b * (c + d * x) * hs2 + b * x * hq1
  generalize a + b * x ^ 2 = D1 at *
  field_simp
  linear_combination -key

theorem rubi01_01_02_09Rule009TwoSqrtsOfLinearOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_09Rule009TwoSqrtsOfLinearOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_09Rule009TwoSqrtsOfLinearOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_09Rule009TwoSqrtsOfLinearOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_09Rule009TwoSqrtsOfLinearOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule009TwoSqrtsOfLinearOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show 2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2) = 2 * (a * e ^ 2 + c * d ^ 2) * a * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)) (H2)) (H4)
  refine ⟨⟨H5, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn1⟩, hn1⟩, ?_⟩
  have hn2 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => H3 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : (n + 1) * (c * e * f + c * d * g) ≠ 0 := by
    rw [show (n + 1) * (c * e * f + c * d * g) = (n + 1) * c * (d * g + e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn2)) (H3)
  have hn4 : (n + 1) * (e * f + d * g) ≠ 0 := by
    rw [show (n + 1) * (e * f + d * g) = (n + 1) * (d * g + e * f) by ring]
    exact mul_ne_zero (H2) (H3)
  refine ⟨⟨⟨H4, hp2.1⟩, H6⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn5 : c * e * f + c * d * g ≠ 0 := by
    rw [show c * e * f + c * d * g = c * (d * g + e * f) by ring]
    exact mul_ne_zero (hn2) (H3)
  have hn6 : e * f + d * g ≠ 0 := fun h => H3 (by linear_combination h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c * e * f + c * d * g = D3 at *
  generalize eD4 : e * f + d * g = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule070TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule074TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule074TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule074TwoLinearPowersTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule074TwoLinearPowersTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule074TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule074TwoLinearPowersTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule074TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = 1 - p := by linear_combination hq2
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 2) (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 2 + -1) (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 1) (r := P.pow (d + e * x) (1 - p) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : c * g * (n + p + 2) ≠ 0 := by
    rw [show c * g * (n + p + 2) = c * g * (n + p + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn2) (H2)) (H3)
  refine ⟨⟨⟨hp7.1, H5⟩, H6⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, mul_ne_zero (H2) (H3)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize P.pow (d + e * x) (1 - p) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_09Rule074TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule074TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule074TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule074TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule074TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule074TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule035LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule035LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule035LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule035LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule035LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule035LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule035LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : c * (m + 2 * p + 2) ≠ 0 := by
    rw [show c * (m + 2 * p + 2) = c * (m + 2 * p + 2) by ring]
    exact mul_ne_zero (hn2) (H1)
  refine ⟨⟨H3, H4⟩, ⟨⟨⟨H3, hp1.1⟩, hn3⟩, mul_ne_zero (H2) (H1)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_09Rule035LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule035LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule035LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule035LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule035LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule035LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : (m + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + a * e ^ 2) = (m + 1) * (a * e ^ 2 + c * d ^ 2) by ring]
    exact mul_ne_zero (H1) (H2)
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn1⟩, hn1⟩, ?_⟩
  have hn2 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
