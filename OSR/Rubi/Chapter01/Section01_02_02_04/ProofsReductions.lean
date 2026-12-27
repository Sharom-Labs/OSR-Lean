module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules085To100OfXPowerOverQuadraticBinomialAndSqrtQuartic
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.conditions rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.body rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.result rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := m + 2) (r := P.pow x m * x ^ 2) 1 2 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := fun h => H6 (by linear_combination (d + e * x ^ 2) * h)
  have hn2 := L.ne_zero_of_root_ne_zero H5 hn1
  have hn3 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨hp3.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5⟩, mul_ne_zero (mul_ne_zero (H2) (H1)) (H3)⟩, mul_ne_zero (mul_ne_zero (H2) (H1)) (H3)⟩, fun _ => hn3⟩, ?_⟩
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => H6 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn5 : d + e * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  generalize P.pow x m = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  simp only [show (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = X2 ^ 2 by ring] at *
  generalize eD1 : -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : d + e * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_real : rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.HoldsForAllExponents .real := rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_complex : rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.conditions rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.body rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.result rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := m + 2) (r := P.pow x m * x ^ 2) 1 2 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H6 (by linear_combination (d + e * x ^ 2) * h)
  have hn2 := L.ne_zero_of_root_ne_zero H5 hn1
  have hn3 : a + c * x ^ 4 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨hp3.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5⟩, mul_ne_zero (mul_ne_zero (H2) (H1)) (H3)⟩, mul_ne_zero (mul_ne_zero (H2) (H1)) (H3)⟩, fun _ => hn3⟩, ?_⟩
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => H6 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn5 : d + e * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  generalize P.pow x m = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  simp only [show (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = X2 ^ 2 by ring] at *
  generalize eD1 : -(c * x ^ 4) + X2 ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : d + e * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_real : rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.HoldsForAllExponents .real := rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_complex : rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
