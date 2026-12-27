module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: reductions with denominators as their only conditions -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_09Rule096LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule096LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.conditions rubi01_01_02_09Rule096LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.body rubi01_01_02_09Rule096LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.result rubi01_01_02_09Rule096LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule096LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule096LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 2 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 3)⁻¹) 1 (-3) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 3) (r := P.pow (d + e * x) m * ((d + e * x) ^ 3)⁻¹) 1 (-3) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : 2 * m - 1 ≠ 0 := fun h => H3 (by linear_combination h)
  have hn2 : c * g * (2 * m + -1 * 1) ≠ 0 := by
    rw [show c * g * (2 * m + -1 * 1) = c * g * (2 * m - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : I.root (f + g * x) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn4 := L.ne_zero_of_root_ne_zero H5 hn3
  have hn5 : f + g * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (f + g * x) 2 * h)
  have hn7 := L.ne_zero_of_root_ne_zero H6 hn6
  have hn8 : a + c * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨hp3.1, ⟨H5, H6⟩, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, hn2⟩, hn2⟩, fun _ => hn5, fun _ => hn8⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn9 : 2 * m + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X2 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * m + -1 * 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_02_09Rule096LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_real : rubi01_01_02_09Rule096LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule096LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule096LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_complex : rubi01_01_02_09Rule096LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule096LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.conditions rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.body rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.result rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn3 : f + g * x ≠ 0 := by
    by_cases hg : g = 0
    · simpa [hg] using H1
    · exact fun h => E.quadratic f g 0 x
        (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
        (by simpa using hg) (by linear_combination 1 * h)
  have hn4 : f + g * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (H7) ((L.root_ne_zero H5 hn4))
  refine ⟨⟨hp3.1, ⟨H5, H6⟩, hn5⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩, fun _ => hn4, fun _ => hn1⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne_zero H5 hn4)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X2 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * m + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_real : rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_complex : rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion.conditions rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion.body rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion.result rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  have H1 := hc
  obtain ⟨⟨⟨H2, H3⟩, H4⟩, H5⟩ := hF
  replace H3 := H3.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H3 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := e + f * x) (e := 3 * 2⁻¹) (r := I.root (e + f * x) 2 * (e + f * x)) 1 H3
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H5 ⊢
  have hn1 : I.root (a + b * x ^ 2) 2 ≠ 0 := fun h => H5 (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2 * (e + f * x)) * h)
  have hn2 : I.root (c + d * x) 2 ≠ 0 := fun h => H5 (by linear_combination (I.root (a + b * x ^ 2) 2 * I.root (e + f * x) 2 * (e + f * x)) * h)
  have hn3 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H3)))
  have hn4 : I.root (e + f * x) 2 * (e + f * x) * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (e + f * x) 2 * (e + f * x) * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (e + f * x) 2 * (e + f * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H3)))) ((L.pow.ne_zero _ _ H3))
  have hn5 : c * f - d * e ≠ 0 := fun h => H1 (by linear_combination h)
  have hn6 : d * e + -1 * c * f ≠ 0 := fun h => hn5 (by linear_combination -h)
  refine ⟨⟨⟨⟨⟨H2, hr1⟩, H4⟩, hn3⟩, H2, ⟨Or.inr hp1.1, H4⟩, hn4⟩, ⟨hn6, hn6⟩, ?_⟩
  have hx1 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H3))
  have hx2 : e + f * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H2
  generalize I.root (e + f * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (a + b * x ^ 2) 2 = X3 at *
  obtain rfl : e = -(f * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : d * (-(f * x) + X1 ^ 2) + -1 * (-(d * x) + X2 ^ 2) * f = D1 at *
  generalize eD2 : (-(f * x) + X1 ^ 2) + f * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.conditions rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.body rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.result rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hn1 : d * g - e * f ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : (m + 1) * (e * f + -1 * d * g) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (e * f + -1 * d * g) * (c * d ^ 2 + a * e ^ 2) = (-1) * (d * g - e * f) * (m + 1) * (a * e ^ 2 + c * d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)) (H3)
  have hn3 : 2 * (m + 1) * (e * f + -1 * d * g) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show 2 * (m + 1) * (e * f + -1 * d * g) * (c * d ^ 2 + a * e ^ 2) = (-2) * (d * g - e * f) * (m + 1) * (a * e ^ 2 + c * d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)) (H3)
  have hn4 : I.root (f + g * x) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn5 := L.ne_zero_of_root_ne_zero H5 hn4
  have hn6 : f + g * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => H7 (by linear_combination I.root (f + g * x) 2 * h)
  have hn8 := L.ne_zero_of_root_ne_zero H6 hn7
  have hn9 : a + c * x ^ 2 ≠ 0 := fun h => hn8 (by linear_combination h)
  refine ⟨⟨hp1.1, ⟨H5, H6⟩, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H5⟩, H6⟩, hn2⟩, hn3⟩, fun _ => hn6, fun _ => hn9⟩, ?_⟩
  have hn10 : e * f + -1 * d * g ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn11 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => H3 (by linear_combination h)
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

theorem rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_real : rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_complex : rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule104LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
