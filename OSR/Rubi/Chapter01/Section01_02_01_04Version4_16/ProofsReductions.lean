module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules001To020OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules021To040OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules041To066OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules068To093WithSqrtOfLinearOrQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules094To109OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Toolkit.HalfShift
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm.conditions rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm.body rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm.result rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, hq3, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  obtain rfl : n = -p - 2 := by linear_combination -hq3
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := (-p - 2) + 1) (r := P.pow (f + g * x) (-p - 2) * (f + g * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := (-p - 2) + 1 + -1) (r := P.pow (f + g * x) (-p - 2)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : b * e * g - c * d * g - c * e * f ≠ 0 := fun h => H2 (by linear_combination h)
  have hn3 : ((-p - 2) + 1) * (c * e * f + c * d * g + -1 * b * e * g) ≠ 0 := by
    rw [show ((-p - 2) + 1) * (c * e * f + c * d * g + -1 * b * e * g) = (b * e * g - c * d * g - c * e * f) * (p + 1) by ring]
    exact mul_ne_zero (hn2) (H3)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn4 : (-p - 2) + 1 ≠ 0 := fun h => H3 (by linear_combination -h)
  have hn5 : c * e * f + c * d * g + -1 * b * e * g ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize P.pow (f + g * x) (-p - 2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-p - 2) + 1 = D2 at *
  generalize eD3 : c * e * f + c * d * g + -1 * b * e * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm_holds_real : rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_01_04Version4_16Rule016TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.conditions rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.body rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.result rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_01_04Version4_16Rule017TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_04Version4_16Rule033TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule033TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.conditions rubi01_02_01_04Version4_16Rule033TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.body rubi01_02_01_04Version4_16Rule033TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.result rubi01_02_01_04Version4_16Rule033TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule033TwoLinearPowersTimesQuadraticBinomialPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule033TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_04Version4_16Rule033TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_02_01_04Version4_16Rule033TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_01_04Version4_16Rule033TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_04Version4_16Rule033TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_02_01_04Version4_16Rule033TwoLinearPowersTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_01_04Version4_16Rule033TwoLinearPowersTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PowAddHalfEqMulRootLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.conditions rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.body rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.result rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hF
  obtain ⟨hr1, hp2⟩ := S (d + e * x) m (by simpa using hc) H1
  simp only [hp2.2, and_true]
  have hn1 : I.root (f + g * x) 2 ≠ 0 := fun h => H3 (by linear_combination (a + b * x + c * x ^ 2) * h)
  have hn2 : I.root (d + e * x) 2 * I.root (f + g * x) 2 ≠ 0 := by
    rw [show I.root (d + e * x) 2 * I.root (f + g * x) 2 = I.root (d + e * x) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H1))) (hn1)
  have hn3 : a + b * x + c * x ^ 2 ≠ 0 := fun h => H3 (by linear_combination I.root (f + g * x) 2 * h)
  have hn4 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H2⟩, hn2⟩, hp2.1, hn4⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H1))
  have hx2 : I.root (f + g * x) 2 ≠ 0 := hn1
  generalize I.root (d + e * x) 2 = X1 at *
  generalize P.pow (d + e * x) m = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  field_simp

theorem rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting_holds_real : rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting_holds_complex : rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule061LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PowAddHalfEqMulRootLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.conditions rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.body rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.result rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_real : rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_complex : rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule062LinearPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PowAddHalfEqMulRootLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.conditions rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.body rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.result rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hF
  obtain ⟨hr1, hp2⟩ := S (f + g * x) n (by simpa using hc) H1
  simp only [hp2.2, and_true]
  have hn1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => H3 (by linear_combination (d + e * x) * h)
  have hn2 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (hn1) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H1)))
  have hn3 : d + e * x ≠ 0 := fun h => H3 (by linear_combination I.root (a + b * x + c * x ^ 2) 2 * h)
  have hn4 : d + e * x ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H2⟩, hn2⟩, hp2.1, hn4⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H1))
  have hx2 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := hn1
  generalize I.root (f + g * x) 2 = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  field_simp

theorem rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting_holds_real : rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting_holds_complex : rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule102LinearPowerOverProductOfLinearAndSqrtQuadraticRewriting_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.conditions rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.body rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.result rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting_holds_real : rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting_holds_complex : rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule011LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule011LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.conditions rubi01_02_01_04Version4_16Rule011LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.body rubi01_02_01_04Version4_16Rule011LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.result rubi01_02_01_04Version4_16Rule011LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule011LinearPowerTimesQuadraticBinomialPowerOverLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule011LinearPowerTimesQuadraticBinomialPowerOverLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : 2 * (-(c * d ^ 2) / e ^ 2) * e * p * (d + e * x) ≠ 0 := by
    rw [show 2 * (-(c * d ^ 2) / e ^ 2) * e * p * (d + e * x) = ((-2) * c * p * d ^ 2 * (d + e * x)) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H3)) (pow_ne_zero _ H1)) (H6)) (H2)
  refine ⟨⟨hp4.1, H5⟩, ⟨⟨⟨H4, hp1.1⟩, hn3⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (H3)⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_04Version4_16Rule011LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_real : rubi01_02_01_04Version4_16Rule011LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule011LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule011LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_complex : rubi01_02_01_04Version4_16Rule011LinearPowerTimesQuadraticBinomialPowerOverLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule011LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.body) rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.result rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.conditions rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.body rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c at *
  have h0 := hc.2.2.1
  by_cases h2 : c = 0
  · exact .of_forall fun y => by simp_all
  · exact (eventually_ne_zero_quadratic a 0 h2 x).mono fun y h => by simpa using h

theorem rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_04Version4_16Rule071LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.body) rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.result rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "f" = f, env "g" = g at *
  obtain ⟨H1, H2, H3⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn4, ⟨⟨H4, H5⟩, H6, H7⟩⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn5 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H5 hn5)) (H7)
  refine ⟨⟨hp1.1, ⟨H6, H5⟩, hn6⟩, ⟨⟨⟨⟨⟨hp1.1, H6⟩, H5⟩, mul_ne_zero (H3) (H1)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)⟩, fun _ => hn1, fun _ => hn5⟩, ?_⟩
  have hx1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H5 hn5)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  obtain rfl : a = -(b * x) - c * x ^ 2 + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X3 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(b * x) - c * x ^ 2 + X2 ^ 2) + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : e * (-(g * x) + X3 ^ 2) + -1 * d * g = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.conditions rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.body rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have h0 := hc.2.1
  by_cases h2 : c = 0
  · by_cases h1 : b = 0
    · exact .of_forall fun y => by simp_all
    · exact (eventually_ne_zero_linear a h1 x).mono fun y h => by simpa [h2] using h
  · exact eventually_ne_zero_quadratic a b h2 x

theorem rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.heads rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.heads rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.heads], fun E _ => ⟨rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_04Version4_16Rule084OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule084OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion.conditions rubi01_02_01_04Version4_16Rule084OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion.body rubi01_02_01_04Version4_16Rule084OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion.result rubi01_02_01_04Version4_16Rule084OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule084OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule084OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨⟨H2, H3⟩, H4⟩, H5⟩ := hF
  replace H2 := H2.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H2 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + e * x) (e := 3 * 2⁻¹) (r := I.root (d + e * x) 2 * (d + e * x)) 1 H2
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H5 ⊢
  have hn1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => H5 (by linear_combination (I.root (d + e * x) 2 * I.root (f + g * x) 2 * (d + e * x)) * h)
  have hn2 : I.root (f + g * x) 2 ≠ 0 := fun h => H5 (by linear_combination (I.root (a + b * x + c * x ^ 2) 2 * I.root (d + e * x) 2 * (d + e * x)) * h)
  have hn3 : I.root (d + e * x) 2 * I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (d + e * x) 2 * I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (d + e * x) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H2)))) (hn2)
  have hn4 : I.root (d + e * x) 2 * (d + e * x) * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (d + e * x) 2 * (d + e * x) * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (d + e * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H2)))) ((L.pow.ne_zero _ _ H2))
  refine ⟨⟨⟨⟨⟨hr1, H3⟩, H4⟩, hn3⟩, H3, ⟨Or.inr hp1.1, H4⟩, hn4⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H2))
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H3
  generalize I.root (d + e * x) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : e * (-(g * x) + X2 ^ 2) + -1 * (-(e * x) + X1 ^ 2) * g = D1 at *
  generalize eD2 : (-(e * x) + X1 ^ 2) + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_04Version4_16Rule084OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_04Version4_16Rule084OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule084OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule084OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion_holds_complex : rubi01_02_01_04Version4_16Rule084OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule084OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule085OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule085OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticBinomialExpansion.conditions rubi01_02_01_04Version4_16Rule085OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticBinomialExpansion.body rubi01_02_01_04Version4_16Rule085OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticBinomialExpansion.result rubi01_02_01_04Version4_16Rule085OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule085OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule085OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨⟨H2, H3⟩, H4⟩, H5⟩ := hF
  replace H2 := H2.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H2 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + e * x) (e := 3 * 2⁻¹) (r := I.root (d + e * x) 2 * (d + e * x)) 1 H2
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H5 ⊢
  have hn1 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => H5 (by linear_combination (I.root (d + e * x) 2 * I.root (f + g * x) 2 * (d + e * x)) * h)
  have hn2 : I.root (f + g * x) 2 ≠ 0 := fun h => H5 (by linear_combination (I.root (a + c * x ^ 2) 2 * I.root (d + e * x) 2 * (d + e * x)) * h)
  have hn3 : I.root (d + e * x) 2 * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (d + e * x) 2 * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (d + e * x) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H2)))) (hn2)
  have hn4 : I.root (d + e * x) 2 * (d + e * x) * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (d + e * x) 2 * (d + e * x) * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (d + e * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H2)))) ((L.pow.ne_zero _ _ H2))
  refine ⟨⟨⟨⟨⟨hr1, H3⟩, H4⟩, hn3⟩, H3, ⟨Or.inr hp1.1, H4⟩, hn4⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H2))
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H3
  generalize I.root (d + e * x) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : e * (-(g * x) + X2 ^ 2) + -1 * (-(e * x) + X1 ^ 2) * g = D1 at *
  generalize eD2 : (-(e * x) + X1 ^ 2) + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_04Version4_16Rule085OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_02_01_04Version4_16Rule085OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule085OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule085OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_02_01_04Version4_16Rule085OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule085OneOverProductOfLinearToThreeHalvesAndSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule086LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule086LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.conditions rubi01_02_01_04Version4_16Rule086LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.body rubi01_02_01_04Version4_16Rule086LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.result rubi01_02_01_04Version4_16Rule086LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule086LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule086LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.root (f + g * x) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (a + b * x + c * x ^ 2) 2 * h)
  have hn2 := L.ne_zero_of_root_ne_zero H5 hn1
  have hn3 : f + g * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (f + g * x) 2 * h)
  have hn5 := L.ne_zero_of_root_ne_zero H6 hn4
  have hn6 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨hp1.1, ⟨H5, H6⟩, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, mul_ne_zero (mul_ne_zero (H3) (H1)) (H2)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)) (H2)⟩, fun _ => hn3, fun _ => hn6⟩, ?_⟩
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) - c * x ^ 2 + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(b * x) - c * x ^ 2 + X3 ^ 2) + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : e * (-(g * x) + X2 ^ 2) + -1 * d * g = D4 at *
  generalize eD5 : c * d ^ 2 + -1 * b * d * e + (-(b * x) - c * x ^ 2 + X3 ^ 2) * e ^ 2 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem rubi01_02_01_04Version4_16Rule086LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction_holds_real : rubi01_02_01_04Version4_16Rule086LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule086LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule086LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction_holds_complex : rubi01_02_01_04Version4_16Rule086LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule086LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule087LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule087LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.conditions rubi01_02_01_04Version4_16Rule087LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.body rubi01_02_01_04Version4_16Rule087LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.result rubi01_02_01_04Version4_16Rule087LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule087LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule087LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.root (f + g * x) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn2 := L.ne_zero_of_root_ne_zero H5 hn1
  have hn3 : f + g * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (f + g * x) 2 * h)
  have hn5 := L.ne_zero_of_root_ne_zero H6 hn4
  have hn6 : a + c * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨hp1.1, ⟨H5, H6⟩, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, mul_ne_zero (mul_ne_zero (H3) (H1)) (H2)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)) (H2)⟩, fun _ => hn3, fun _ => hn6⟩, ?_⟩
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : e * (-(g * x) + X2 ^ 2) + -1 * d * g = D4 at *
  generalize eD5 : c * d ^ 2 + (-(c * x ^ 2) + X3 ^ 2) * e ^ 2 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem rubi01_02_01_04Version4_16Rule087LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_real : rubi01_02_01_04Version4_16Rule087LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule087LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule087LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_complex : rubi01_02_01_04Version4_16Rule087LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule087LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule092LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule092LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction.conditions rubi01_02_01_04Version4_16Rule092LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction.body rubi01_02_01_04Version4_16Rule092LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction.result rubi01_02_01_04Version4_16Rule092LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule092LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule092LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn3 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H2
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (H7) ((L.root_ne_zero H5 hn4))
  refine ⟨⟨hp1.1, ⟨H5, H6⟩, hn5⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, mul_ne_zero (H3) (H1)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)⟩, fun _ => hn4, fun _ => hn1⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero H5 hn4)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) - c * x ^ 2 + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(b * x) - c * x ^ 2 + X3 ^ 2) + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : c * d ^ 2 + -1 * b * d * e + (-(b * x) - c * x ^ 2 + X3 ^ 2) * e ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_02_01_04Version4_16Rule092LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction_holds_real : rubi01_02_01_04Version4_16Rule092LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule092LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_04Version4_16Rule092LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction_holds_complex : rubi01_02_01_04Version4_16Rule092LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule092LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.conditions rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.body rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.result rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn3 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H2
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (H7) ((L.root_ne_zero H5 hn4))
  refine ⟨⟨hp1.1, ⟨H5, H6⟩, hn5⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, mul_ne_zero (H3) (H1)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)⟩, fun _ => hn4, fun _ => hn1⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero H5 hn4)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : c * d ^ 2 + (-(c * x ^ 2) + X3 ^ 2) * e ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_real : rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_complex : rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_04Version4_16Rule032TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule032TwoLinearPowersTimesQuadraticPowerClosedForm.conditions rubi01_02_01_04Version4_16Rule032TwoLinearPowersTimesQuadraticPowerClosedForm.body rubi01_02_01_04Version4_16Rule032TwoLinearPowersTimesQuadraticPowerClosedForm.result rubi01_02_01_04Version4_16Rule032TwoLinearPowersTimesQuadraticPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule032TwoLinearPowersTimesQuadraticPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule032TwoLinearPowersTimesQuadraticPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
    env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, hq3, H1, H2, H3⟩ := hc
  obtain rfl : m = 1 - p := by linear_combination hq2
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := 1 - p + -1 * 2)
      (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x))
      1 1 H5 rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1)
      (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := 1 - p + -1 * 2 + -1)
      (r := P.pow (d + e * x) (1 - p) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  have hp6 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1)
      (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, mul_ne_zero (mul_ne_zero H2 H3) H1⟩, ?_⟩
  have hx : d + e * x ≠ 0 := L.pow.ne_zero _ _ H4
  have key : e ^ 2 * ((-p - 1) * e * (f + g * x) * (a + b * x + c * x ^ 2) +
      (n + 1) * g * (d + e * x) * (a + b * x + c * x ^ 2) +
      (p + 1) * (d + e * x) * (f + g * x) * (b + 2 * c * x)) -
      c * g * (n + p + 2) * (d + e * x) ^ 3 = 0 := by
    linear_combination (d * g * n + d * g - e * f * p - e * f + e * g * n * x - e * g * p * x) *
      hq1 + (d + e * x) ^ 2 * hq3
  generalize P.pow (d + e * x) (1 - p) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + p + 2 = D2 at *
  field_simp
  linear_combination X1 * X2 * X3 * key

theorem rubi01_02_01_04Version4_16Rule032TwoLinearPowersTimesQuadraticPowerClosedForm_holds_real : rubi01_02_01_04Version4_16Rule032TwoLinearPowersTimesQuadraticPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_01_04Version4_16Rule032TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_04Version4_16Rule032TwoLinearPowersTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_04Version4_16Rule032TwoLinearPowersTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_01_04Version4_16Rule032TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_04Version4_16Rule014TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule014TwoLinearPowersTimesQuadraticPowerClosedForm.conditions rubi01_02_01_04Version4_16Rule014TwoLinearPowersTimesQuadraticPowerClosedForm.body rubi01_02_01_04Version4_16Rule014TwoLinearPowersTimesQuadraticPowerClosedForm.result rubi01_02_01_04Version4_16Rule014TwoLinearPowersTimesQuadraticPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule014TwoLinearPowersTimesQuadraticPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule014TwoLinearPowersTimesQuadraticPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, hq3, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = -p := by linear_combination hq2
  have hn2 : c * e ≠ 0 := by
    rw [show c * e = c * e by ring]
    exact mul_ne_zero (H3) (H2)
  obtain rfl : f = g * (b * e - c * d) / (c * e) := (eq_div_iff (hn2)).2 (by linear_combination hq3)
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-p) + -1 * 1) (r := P.pow (d + e * x) (-p) * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (d + e * x) (-p) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := g * (b * e - c * d) / (c * e) + g * x) (e := n + -1) (r := P.pow (g * (b * e - c * d) / (c * e) + g * x) n * (g * (b * e - c * d) / (c * e) + g * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn3 : n + p + 1 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : c * ((-p) + -1 * n + -1 * 1) ≠ 0 := by
    rw [show c * ((-p) + -1 * n + -1 * 1) = (-1) * c * (n + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn3)
  refine ⟨⟨⟨⟨hp1.1, H5⟩, hp2.1⟩, hn4⟩, ?_⟩
  have hn5 : g ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show g * (b * e - c * d) / (c * e) + g * x = g * ((b * e - c * d + c * e * x) / (c * e)) by (field_simp <;> ring), h, zero_mul])
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx2 : g * (b * e - c * d) / (c * e) + g * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn6 : (-p) + -1 * n + -1 * 1 ≠ 0 := fun h => hn3 (by linear_combination -h)
  generalize P.pow (d + e * x) (-p) = X1 at *
  generalize P.pow (g * (b * e - c * d) / (c * e) + g * x) n = X2 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : g * (b * e - c * d) / (c * e) + g * x = D2 at *
  generalize eD3 : (-p) + -1 * n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_01_04Version4_16Rule014TwoLinearPowersTimesQuadraticPowerClosedForm_holds_real : rubi01_02_01_04Version4_16Rule014TwoLinearPowersTimesQuadraticPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_01_04Version4_16Rule014TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_04Version4_16Rule014TwoLinearPowersTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_04Version4_16Rule014TwoLinearPowersTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_01_04Version4_16Rule014TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi
