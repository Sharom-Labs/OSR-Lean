module

public import OSR.FractionalPower.PrincipalValues.Statement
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

/-! # Rubi section 1.2.1.3: reductions with denominators as their only conditions -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  refine ⟨⟨H3, H1, H2⟩, ?_⟩
  ring

theorem rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule083TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule092LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule092LinearPowerTimesLinearTimesQuadraticPowerExpansion.conditions rubi01_02_01_03Rule092LinearPowerTimesLinearTimesQuadraticPowerExpansion.body rubi01_02_01_03Rule092LinearPowerTimesLinearTimesQuadraticPowerExpansion.result rubi01_02_01_03Rule092LinearPowerTimesLinearTimesQuadraticPowerExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule092LinearPowerTimesLinearTimesQuadraticPowerExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule092LinearPowerTimesLinearTimesQuadraticPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨hp1.1, H3⟩, H2, H3⟩, ⟨H1, H1⟩, ?_⟩
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  field_simp
  ring

theorem rubi01_02_01_03Rule092LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_real : rubi01_02_01_03Rule092LinearPowerTimesLinearTimesQuadraticPowerExpansion.HoldsForAllExponents .real := rubi01_02_01_03Rule092LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule092LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_complex : rubi01_02_01_03Rule092LinearPowerTimesLinearTimesQuadraticPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule092LinearPowerTimesLinearTimesQuadraticPowerExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction.body rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction.result rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := g) (e := (k1 : 𝕜)) (r := g ^ k1) k1 (H3)
      (by push_cast; ring) (rfl)
  have hz1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := hz1
  have hp3 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜) + -1 * 1) (r := P.pow (d + e * x) m * ((d + e * x) ^ k1 * (d + e * x)⁻¹)) 1 (k1 - 1) H5 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz2 : e ^ (k1 - 1) = e ^ k1 * e⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜) + -1 * 1) (r := e ^ k1 * e⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz2)
  have hp6 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by push_cast; ring) (rfl)
  have hz3 : (d + e * x) ^ (k1 - 2) = (d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-2) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (d + e * x) ^ (k1 - 2) = (d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹ := hz3
  have hp7 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹)) 1 (k1 - 2) H5 rfl
      (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp9 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e * x) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (rfl)
  have hp10 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜) + -1 * 2) (r := (d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, and_true]
  refine ⟨⟨⟨H5, H7⟩, ⟨⟨hp6.1, hp1.1⟩, hp2.1, hp9.1⟩, hp2.1, hp10.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1, mul_ne_zero (mul_ne_zero (H4) (mul_ne_zero ((zpow_ne_zero k1 H2)) (inv_ne_zero (H2)))) (H1)⟩, hp6.1, mul_ne_zero (mul_ne_zero (H4) ((zpow_ne_zero k1 H2))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize g ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + (k1 : 𝕜) + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion.conditions rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion.body rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion.result rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : d + e * x ≠ 0 := fun h => H4 (by linear_combination (f + g * x) * h)
  have hn2 : d + e * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : f + g * x ≠ 0 := fun h => H4 (by linear_combination (d + e * x) * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : d * g - e * f ≠ 0 := fun h => H2 (by linear_combination h)
  have hn6 : e * (e * f + -1 * d * g) ≠ 0 := by
    rw [show e * (e * f + -1 * d * g) = (-1) * e * (d * g - e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn5)
  refine ⟨⟨⟨hp1.1, hn2⟩, hp1.1, hn4⟩, ⟨hn6, hn6⟩, ?_⟩
  have hn7 : e * f + -1 * d * g ≠ 0 := fun h => hn5 (by linear_combination -h)
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : e * f + -1 * d * g = D1 at *
  generalize eD2 : a + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : f + g * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion_holds_real : rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion.HoldsForAllExponents .real := rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion_holds_complex : rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction.result rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn3 : (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (m + 1) * (a * e ^ 2 - b * d * e + c * d ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.body) rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.result rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  replace hN := hN.mono fun v hv => hv.2
  obtain ⟨hn3, ⟨⟨H5, H6⟩, H7⟩⟩ := hF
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
  refine ⟨⟨hp1.1, ⟨H6, H7⟩, hn8⟩, ⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, mul_ne_zero (H1) (H4)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H4)⟩, fun _ => hn7, fun _ => hn4⟩, ?_⟩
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
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.conditions rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.body rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have h0 := hc.2.2.1
  by_cases h2 : c = 0
  · by_cases h1 : b = 0
    · exact .of_forall fun y => by simp_all
    · exact (eventually_ne_zero_linear a h1 x).mono fun y h => by simpa [h2] using h
  · exact eventually_ne_zero_quadratic a b h2 x

theorem rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads], fun E _ => ⟨rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction.heads], fun E _ => ⟨rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_03Rule094LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

end

end OSR.Rubi
