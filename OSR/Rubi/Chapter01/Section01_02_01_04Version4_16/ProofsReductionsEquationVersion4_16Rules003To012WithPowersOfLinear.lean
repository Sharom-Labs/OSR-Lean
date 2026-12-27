module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules001To020OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: reductions with an equation between the parameters -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting.conditions rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting.body rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting.result rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H3, H1, H2⟩, hp1.1⟩, ?_⟩
  have hx1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x n = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting_holds_real : rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting_holds_complex : rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction.conditions rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction.body rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction.result rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, hq1, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 : d * g - e * f ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : b * e - 2 * c * d ≠ 0 := fun h => H2 (by
    rw [show b ^ 2 + -4 * (d * (b * e - c * d) / e ^ 2) * c = (b * e - 2 * c * d) * ((b * e - 2 * c * d) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn4 : p * (2 * c * d + -1 * b * e) * (e * f + -1 * d * g) ≠ 0 := by
    rw [show p * (2 * c * d + -1 * b * e) * (e * f + -1 * d * g) = (d * g - e * f) * p * (b * e - 2 * c * d) by ring]
    exact mul_ne_zero (mul_ne_zero (hn2) (H4)) (hn3)
  refine ⟨⟨H5, H6⟩, ⟨⟨⟨hp1.1, H6⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn5 : 2 * c * d + -1 * b * e ≠ 0 := fun h => hn3 (by linear_combination -h)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : 2 * c * d + -1 * b * e = D2 at *
  generalize eD3 : e * f + -1 * d * g = D3 at *
  generalize eD4 : d + e * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction_holds_real : rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction_holds_complex : rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x) * ((d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hb1 : (d + e * x) ^ k1 = (d + e * x) ^ k1 := rfl
  have hp2 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜)) (r := P.pow (d + e * x) m * (d + e * x) ^ k1) 1 k1 H3 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hn3 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = ((b * e - c * d + c * e * x)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (hn2) (pow_ne_zero _ H2)
  have hp3 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x) (e := (k1 : 𝕜)) (r := (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by push_cast; ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨hp2.1, H4⟩, ⟨H1, H2⟩, hp3.1⟩, ?_⟩
  ring

theorem rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting.conditions rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting.body rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting.result rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H3, H1, H2⟩, hp1.1⟩, ?_⟩
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hx1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x n = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_real : rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_complex : rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1) k1 (L.pow.ne_zero _ _ H3)
      (by push_cast; ring) (rfl)
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x) * ((d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ = ((b * e - c * d + c * e * x)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (hn2) (pow_ne_zero _ H2)
  have hz1 : (b * e - c * d + c * e * x) ^ (-k1) = ((b * e - c * d + c * e * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹) (e := -1 * (k1 : 𝕜)) (r := ((b * e - c * d + c * e * x) ^ k1)⁻¹ * (e ^ k1) ^ 2) (-k1) (hn3)
      (by push_cast; ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ = (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, ← zpow_mul e, show (-2 : ℤ) * (-k1) = 2 * k1 by ring, hz1, hz2])
  have hz3 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ^ k1 = (d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ := by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c * e * x) * e ^ (-2 : ℤ) by (field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz3]
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * ((d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹)) 1 k1 H5 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨⟨⟨H1, H2⟩, hp2.1⟩, H4⟩, hp3.1⟩, ?_⟩
  have hx1 : (b * e - c * d + c * e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx2 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize (d + e * x) ^ k1 = X3 at *
  generalize (b * e - c * d + c * e * x) ^ k1 = X4 at *
  generalize e ^ k1 = X5 at *
  field_simp

theorem rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction.conditions rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction.body rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction.result rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, hq1, H2, H3, H4⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H1 (by
    rw [show b ^ 2 + -4 * (d * (b * e - c * d) / e ^ 2) * c = (b * e - 2 * c * d) * ((b * e - 2 * c * d) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : e * p * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) * (d + e * x) ≠ 0 := by
    rw [show e * p * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) * (d + e * x) = ((b * e - 2 * c * d) ^ 2 * p * (d + e * x)) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn2) (H4)) (H7)) (H3)
  have hn4 : d * e * p * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) ≠ 0 := by
    rw [show d * e * p * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) = (d * p * (b * e - 2 * c * d) ^ 2) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H4)) (pow_ne_zero _ hn2)) (H3)
  refine ⟨⟨hp4.1, H6⟩, ⟨⟨⟨H5, hp1.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn5 : b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c ≠ 0 := by
    rw [show b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c = ((b * e - 2 * c * d) ^ 2) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (pow_ne_zero _ hn2) (pow_ne_zero _ H3)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction_holds_real : rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction_holds_complex : rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
