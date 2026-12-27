module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules012To113
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules028To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules038To065OfQuadraticBinomialPower
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules066To090WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
public import OSR.Toolkit.HalfShift
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.conditions rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.body rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.result rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, hq3, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain rfl : n = -p - 2 := by linear_combination -hq3
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := (-p - 2) + 1) (r := P.pow (f + g * x) (-p - 2) * (f + g * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := (-p - 2) + 1 + -1) (r := P.pow (f + g * x) (-p - 2)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : c * ((-p - 2) + 1) * (e * f + d * g) ≠ 0 := by
    rw [show c * ((-p - 2) + 1) * (e * f + d * g) = (-1) * (d * g + e * f) * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn2)) (H3)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn4 : (-p - 2) + 1 ≠ 0 := fun h => H3 (by linear_combination -h)
  have hn5 : e * f + d * g ≠ 0 := fun h => H2 (by linear_combination h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize P.pow (f + g * x) (-p - 2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-p - 2) + 1 = D2 at *
  generalize eD3 : e * f + d * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real := (rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_02_09Rule064TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_09Rule072TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule072TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.conditions rubi01_01_02_09Rule072TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.body rubi01_01_02_09Rule072TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.result rubi01_01_02_09Rule072TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule072TwoLinearPowersTimesQuadraticBinomialPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule072TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, hq3, H1, H2, H3, hn5⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = 1 - p := by linear_combination hq2
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 2) (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) (n) * (f + g * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := (1 - p) + -1 * 2 + -1) (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) (n)) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, mul_ne_zero (mul_ne_zero hn5 H3) (fun h => H1 (by linear_combination h))⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) (1 - p) = X2 at *
  generalize P.pow (f + g * x) (n) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  linear_combination (X1 * X2 * X3 * (d + e * x) ^ 2) * hq3

theorem rubi01_01_02_09Rule072TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_01_02_09Rule072TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real := (rubi01_01_02_09Rule072TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_09Rule072TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_01_02_09Rule072TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_02_09Rule072TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PowAddHalfEqMulRootLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.conditions rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.body rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.result rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hF
  obtain ⟨hr1, hp2⟩ := S (d + e * x) m (by simpa using hc) H1
  simp only [hp2.2, and_true]
  have hn1 : I.root (f + g * x) 2 ≠ 0 := fun h => H3 (by linear_combination (a + c * x ^ 2) * h)
  have hn2 : I.root (d + e * x) 2 * I.root (f + g * x) 2 ≠ 0 := by
    rw [show I.root (d + e * x) 2 * I.root (f + g * x) 2 = I.root (d + e * x) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H1))) (hn1)
  have hn3 : a + c * x ^ 2 ≠ 0 := fun h => H3 (by linear_combination I.root (f + g * x) 2 * h)
  have hn4 : a + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H2⟩, hn2⟩, hp2.1, hn4⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H1))
  have hx2 : I.root (f + g * x) 2 ≠ 0 := hn1
  generalize I.root (d + e * x) 2 = X1 at *
  generalize P.pow (d + e * x) m = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  field_simp

theorem rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_real : rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_complex : rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule023LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_09Rule031LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule031LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.conditions rubi01_01_02_09Rule031LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.body rubi01_01_02_09Rule031LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.result rubi01_01_02_09Rule031LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule031LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule031LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, hn2, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hq : e * f * (m + 2 * p + 2) + d * g * m = 0 :=
    (mul_eq_zero.1 (show c * (e * f * (m + 2 * p + 2) + d * g * m) = 0 by linear_combination hq2)).resolve_left hn2
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn6 : m + 2 * p + 2 ≠ 0 := fun h => H2 (by linear_combination h)
  refine ⟨⟨⟨H6, hp1.1⟩, mul_ne_zero hn2 hn6⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  linear_combination (-(X1 * X2 * (d + e * x))) * hq

theorem rubi01_01_02_09Rule031LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_01_02_09Rule031LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real := (rubi01_01_02_09Rule031LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_09Rule031LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_01_02_09Rule031LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_02_09Rule031LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_09Rule110LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule110LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.conditions rubi01_01_02_09Rule110LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.body rubi01_01_02_09Rule110LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.result rubi01_01_02_09Rule110LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule110LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule110LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨k1, hi1⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H1, H2, H3⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H1 (by push_cast; ring)
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H1) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g * x)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := f + g * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (f + g * x) 2 * ((f + g * x) ^ k1 * (f + g * x)⁻¹)) (k1 - 1) H1
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (f + g * x) ^ k1) k1 ((L.pow.ne_zero _ _ H1))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => H3 (by linear_combination (d + e * x) * h)
  have hn2 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H1)))
  have hn3 : d + e * x ≠ 0 := fun h => H3 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn4 : d + e * x ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H2⟩, hn2⟩, hp2.1, hn4⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H1))
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hs1 := L.root_sq _ hr1
  generalize I.root (f + g * x) 2 = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X1 ^ 2) + g * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_09Rule110LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting_holds_real : rubi01_01_02_09Rule110LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi01_01_02_09Rule110LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule110LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting_holds_complex : rubi01_01_02_09Rule110LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule110LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule008TwoLinearPowersTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule008TwoLinearPowersTimesQuadraticBinomialReduction.conditions rubi01_01_02_09Rule008TwoLinearPowersTimesQuadraticBinomialReduction.body rubi01_01_02_09Rule008TwoLinearPowersTimesQuadraticBinomialReduction.result rubi01_01_02_09Rule008TwoLinearPowersTimesQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule008TwoLinearPowersTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule008TwoLinearPowersTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨rfl, hq1, H1, H2⟩ := hc
  obtain rfl : c = -(d * e) / f := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := -(d * e) / f + d * x) (e := m + 1) (r := P.pow (-(d * e) / f + d * x) m * (-(d * e) / f + d * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := e + f * x) (e := m + 1) (r := P.pow (e + f * x) m * (e + f * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(d * e) / f + d * x) (e := m + 1 + -1) (r := P.pow (-(d * e) / f + d * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := e + f * x) (e := m + 1 + -1) (r := P.pow (e + f * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
    rw [show -(d * e) / f + d * x = d * ((-e + f * x) / f) by (field_simp <;> ring), h, zero_mul])
  have hn2 : d * f * (2 * m + 3) ≠ 0 := by
    rw [show d * f * (2 * m + 3) = d * f * (2 * m + 3) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H1)) (H2)
  refine ⟨⟨H3, H4⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  generalize P.pow (-(d * e) / f + d * x) m = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize eD1 : 2 * m + 3 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_09Rule008TwoLinearPowersTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_09Rule008TwoLinearPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule008TwoLinearPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule008TwoLinearPowersTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_09Rule008TwoLinearPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule008TwoLinearPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule044LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule044LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule044LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule044LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule044LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule044LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule044LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : e ^ 2 * (m + 1) * (m + 2 * p + 2) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) * (m + 2 * p + 2) = (m + 1) * e ^ 2 * (m + 2 * p + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (pow_ne_zero _ H2)) (H3)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H5⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : a + c * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : m + 2 * p + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_09Rule044LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule044LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule044LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule044LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule044LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule044LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (pow_ne_zero _ (H1))) (H3)) (H4)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (pow_ne_zero _ (H1))) (H3)) (H4)⟩, ?_⟩
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : a + c * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  generalize eD3 : m + 2 * p + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_09Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.body) rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.result rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H5⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn2, ⟨⟨H6, H7⟩, H8⟩⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn3 : a + c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H2
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn6 : f + g * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H8 hn3)) ((L.root_ne_zero H7 hn6))
  refine ⟨⟨H6, ⟨H7, H8⟩, hn7⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, H8⟩, mul_ne_zero (H1) (H5)⟩, mul_ne_zero (H1) (H5)⟩, fun _ => hn6, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hn3)
  have hx2 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero H7 hn6)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D2 at *
  generalize eD3 : 2 * m + 5 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.conditions rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.body rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c at *
  have h0 := hc.2.2.1
  by_cases h2 : c = 0
  · exact .of_forall fun y => by simp_all
  · exact (eventually_ne_zero_quadratic a 0 h2 x).mono fun y h => by simpa using h

theorem rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads], fun E _ => ⟨rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads], fun E _ => ⟨rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_01_02_09Rule090LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_01_02_09Rule063TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule063TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.conditions rubi01_01_02_09Rule063TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.body rubi01_01_02_09Rule063TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.result rubi01_01_02_09Rule063TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule063TwoLinearPowersTimesQuadraticBinomialPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule063TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, hq3, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain rfl : f = -(d * g) / e := (eq_div_iff (H2)).2 (by linear_combination hq3)
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := -(d * g) / e + g * x) (e := n + -1) (r := P.pow (-(d * g) / e + g * x) n * (-(d * g) / e + g * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : n + p + 1 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : c * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show c * ((-p) + -1 * n + -1 * 1) = (-1) * c * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  refine ⟨⟨⟨⟨hp1.1, H4⟩, hp2.1⟩, hn4⟩, ?_⟩
  have hn5 : g ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show -(d * g) / e + g * x = g * ((-d + e * x) / e) by (field_simp <;> ring), h, zero_mul])
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hx2 : -(d * g) / e + g * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn6 : (-p) + -1 * n + -1 * 1 ≠ 0 := fun h => hn3 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (-(d * g) / e + g * x) n = X2 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : -(d * g) / e + g * x = D2 at *
  generalize eD3 : (-p) + -1 * n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_09Rule063TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_01_02_09Rule063TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real := (rubi01_01_02_09Rule063TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_09Rule063TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_01_02_09Rule063TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_02_09Rule063TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi
