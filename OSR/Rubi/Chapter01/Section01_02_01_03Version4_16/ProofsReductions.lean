module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules046To069
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules055To082WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction.result rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction.result rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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

theorem rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction.conditions rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction.body rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction.result rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, -, Ho1, Hg1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨hp2.1, H7⟩, ⟨⟨H6, mul_ne_zero (H5) ((L.root_of_pos _ Hg1).2)⟩, H5⟩, ?_⟩
  have hx1 : m ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : a + c * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_real : rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_complex : rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule063LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
