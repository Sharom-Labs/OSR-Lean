module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules027To058WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: reductions with an equation between the parameters -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e * x) ^ 2) 1 2 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp4.1, hp5.1⟩, ⟨⟨⟨hp1.1, H4⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (pow_ne_zero _ (H2)) (H1)⟩, ?_⟩
  have hx1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H2, H3⟩ := hc
  have Hc := H2
  have H1 : e ≠ 0 := fun h => by
    have h1 : c * d ^ 2 = 0 := by linear_combination hq1 + (b * d - a * e) * h
    have h2 : d = 0 := by simpa [Hc] using h1
    exact L.pow.ne_zero _ _ hF.1 (by rw [h, h2]; ring)
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H2⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H4⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (pow_ne_zero _ (H2)) (H1)⟩, ?_⟩
  have hx1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, H3⟩ := hc
  have Hc := H3
  have H2 : e ≠ 0 := fun h => by
    have h1 : c * d ^ 2 = 0 := by linear_combination hq1 + (b * d - a * e) * h
    have h2 : d = 0 := by simpa [Hc] using h1
    exact L.pow.ne_zero _ _ hF.1 (by rw [h, h2]; ring)
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp1.1, H5⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H3) (H1)⟩, mul_ne_zero (H3) (H1)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, H2, H3⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => H1 (by
    rw [show b ^ 2 + -4 * (d * (b * e - c * d) / e ^ 2) * c = (b * e - 2 * c * d) * ((b * e - 2 * c * d) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : e * (p + 1) * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) ≠ 0 := by
    rw [show e * (p + 1) * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) = ((b * e - 2 * c * d) ^ 2 * (p + 1)) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hn2) (H3)) (H2)
  have hn4 : (p + 1) * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c) = ((b * e - 2 * c * d) ^ 2 * (p + 1)) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hn2) (H3)) (pow_ne_zero _ H2)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H4, hp1.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn5 : b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c ≠ 0 := by
    rw [show b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c = ((b * e - 2 * c * d) ^ 2) / (e ^ 2) by (field_simp <;> ring)]
    exact div_ne_zero (pow_ne_zero _ hn2) (pow_ne_zero _ H2)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * (d * (b * e - c * d) / e ^ 2) * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H1, Hc⟩ := hc
  have H2 : e ≠ 0 := fun h => by
    have h1 : c * d ^ 2 = 0 := by linear_combination hq1 + (-(a * e)) * h
    have h2 : d = 0 := by simpa [Hc] using h1
    exact L.pow.ne_zero _ _ hF.1 (by rw [h, h2]; ring)
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * ((-d + e * x) * (d + e * x) / e ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : c * (m + 2 * p + 1) ≠ 0 := by
    rw [show c * (m + 2 * p + 1) = c * (m + 2 * p + 1) by ring]
    exact mul_ne_zero (hn2) (H1)
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
