module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules013To115
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules025To042WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules043To060WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules093To118WithPowersOfLinear
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm.conditions rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm.body rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm.result rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm_holds_real : rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_01_03Rule070TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm.conditions rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm.body rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm.result rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H3, H5⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3) * (d + e * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + 1 + -1) (r := P.pow (d + e * x) ((-1) * 2 * p - 3)) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn5 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => H3 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero two_ne_zero H5) hn5⟩, ?_⟩
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  linear_combination (X1 * X2 * (p + 1) * (d + e * x)) * hq2

theorem rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm_holds_real : rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_01_03Rule046LinearPowerTimesLinearTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_03Rule045TwoLinearsTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule045TwoLinearsTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule045TwoLinearsTimesQuadraticPowerReduction.body rubi01_02_01_03Rule045TwoLinearsTimesQuadraticPowerReduction.result rubi01_02_01_03Rule045TwoLinearsTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule045TwoLinearsTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule045TwoLinearsTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, H3⟩ := hc
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨hF, ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H1))) (H2)) (H3)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H1))) (H3)⟩, ?_⟩
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : 2 * p + 3 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_03Rule045TwoLinearsTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule045TwoLinearsTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule045TwoLinearsTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule045TwoLinearsTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule045TwoLinearsTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule045TwoLinearsTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction.result rubi01_02_01_03Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : e ^ 2 * (m + 1) * (m + 2 * p + 2) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) * (m + 2 * p + 2) = (m + 1) * e ^ 2 * (m + 2 * p + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (pow_ne_zero _ H2)) (H3)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H5⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : m + 2 * p + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_03Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule051LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule051LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule051LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Rule051LinearPowerTimesLinearTimesQuadraticPowerReduction.result rubi01_02_01_03Rule051LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule051LinearPowerTimesLinearTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule051LinearPowerTimesLinearTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (pow_ne_zero _ (H1))) (H3)) (H4)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (pow_ne_zero _ (H1))) (H3)) (H4)⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  generalize eD3 : m + 2 * p + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_03Rule051LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule051LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule051LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule051LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule051LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule051LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.body) rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.result rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn3, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn4 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn6 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H2
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn7 : f + g * x ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hn4)) ((L.root_ne_zero H6 hn7))
  refine ⟨⟨H5, ⟨H6, H7⟩, hn8⟩, ⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, mul_ne_zero (H1) (H4)⟩, mul_ne_zero (H1) (H4)⟩, fun _ => hn7, fun _ => hn4⟩, ?_⟩
  have hx1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hn4)
  have hx2 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero H6 hn7)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) - c * x ^ 2 + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(b * x) - c * x ^ 2 + X3 ^ 2) + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : 2 * m + 5 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.conditions rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.body rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have h0 := hc.2.2.1
  by_cases h2 : c = 0
  · by_cases h1 : b = 0
    · exact .of_forall fun y => by simp_all
    · exact (eventually_ne_zero_linear a h1 x).mono fun y h => by simpa [h2] using h
  · exact eventually_ne_zero_quadratic a b h2 x

theorem rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads], fun E _ => ⟨rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads], fun E _ => ⟨rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_03Rule095LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_03Rule078TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule078TwoLinearPowersTimesQuadraticPowerClosedForm.conditions rubi01_02_01_03Rule078TwoLinearPowersTimesQuadraticPowerClosedForm.body rubi01_02_01_03Rule078TwoLinearPowersTimesQuadraticPowerClosedForm.result rubi01_02_01_03Rule078TwoLinearPowersTimesQuadraticPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule078TwoLinearPowersTimesQuadraticPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule078TwoLinearPowersTimesQuadraticPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_03Rule078TwoLinearPowersTimesQuadraticPowerClosedForm_holds_real : rubi01_02_01_03Rule078TwoLinearPowersTimesQuadraticPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_01_03Rule078TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_03Rule078TwoLinearPowersTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_03Rule078TwoLinearPowersTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_01_03Rule078TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm.conditions rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm.body rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm.result rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hn2 : c * e * m + 2 * c * e * p + 2 * c * e ≠ 0 := by
    rw [show c * e * m + 2 * c * e * p + 2 * c * e = c * e * (m + 2 * p + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (H3)
  obtain rfl : f = g * (b * e * m + b * e * p + b * e - c * d * m) / (c * e * m + 2 * c * e * p + 2 * c * e) := (eq_div_iff (hn2)).2 (by linear_combination hq2)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H4, hp1.1⟩, mul_ne_zero (H2) (H3)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn3 : (c * e * m + 2 * c * e * p + 2 * c * e) ≠ 0 := by
    rw [show (c * e * m + 2 * c * e * p + 2 * c * e) = c * e * (m + 2 * p + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 2 = D2 at *
  generalize eD3 : (c * e * m + 2 * c * e * p + 2 * c * e) = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm_holds_real : rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm.conditions rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm.body rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm.result rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : p + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  refine ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ H2)) hn2) H3⟩, ?_⟩
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  field_simp
  linear_combination -X1 * hq1

theorem rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm_holds_real : rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_01_03Rule043TwoLinearsTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_03Rule069TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule069TwoLinearPowersTimesQuadraticPowerClosedForm.conditions rubi01_02_01_03Rule069TwoLinearPowersTimesQuadraticPowerClosedForm.body rubi01_02_01_03Rule069TwoLinearPowersTimesQuadraticPowerClosedForm.result rubi01_02_01_03Rule069TwoLinearPowersTimesQuadraticPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule069TwoLinearPowersTimesQuadraticPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule069TwoLinearPowersTimesQuadraticPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_03Rule069TwoLinearPowersTimesQuadraticPowerClosedForm_holds_real : rubi01_02_01_03Rule069TwoLinearPowersTimesQuadraticPowerClosedForm.HoldsForAllExponents .real := (rubi01_02_01_03Rule069TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_02_01_03Rule069TwoLinearPowersTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_03Rule069TwoLinearPowersTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_02_01_03Rule069TwoLinearPowersTimesQuadraticPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi
