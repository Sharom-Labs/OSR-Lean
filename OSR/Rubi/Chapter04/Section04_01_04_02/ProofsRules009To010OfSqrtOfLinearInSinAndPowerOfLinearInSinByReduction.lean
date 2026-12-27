module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules001To014WithPowersOfLinearInSin
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.4.2: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_04_02Rule010PowerOfLinearInSinTimesQuadraticBinomialInSinOverSqrtOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule010PowerOfLinearInSinTimesQuadraticBinomialInSinOverSqrtOfLinearInSinReduction.conditions rubi04_01_04_02Rule010PowerOfLinearInSinTimesQuadraticBinomialInSinOverSqrtOfLinearInSinReduction.body rubi04_01_04_02Rule010PowerOfLinearInSinTimesQuadraticBinomialInSinOverSqrtOfLinearInSinReduction.result rubi04_01_04_02Rule010PowerOfLinearInSinTimesQuadraticBinomialInSinOverSqrtOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule010PowerOfLinearInSinTimesQuadraticBinomialInSinOverSqrtOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule010PowerOfLinearInSinTimesQuadraticBinomialInSinOverSqrtOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A, env "C" = C, env "c" = c, env "d" = d at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H6, H7, H8⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H7 H8
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.sin (e + f * x)) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : 2 * m + 3 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 2 (by decide) Ho1' Ho1' (by push_cast; linear_combination (1) * h0)) (fun Ho1' => (by norm_num : (2 : 𝕜) ≠ 0) (by linear_combination h0 - (2) * Ho1'))
  have hn3 : b * f * (2 * m + 3) * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show b * f * (2 * m + 3) * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 = b * f * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 * (2 * m + 3) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H8)) (hn2)
  refine ⟨⟨H6, H7, H8⟩, ⟨⟨hp1.1, H7, hn3⟩, fun _ => hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * C * (2 * a * m + 3 * a - 2 * b * m * I.sin (e + f * x) - b * I.sin (e + f * x)))) / (I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 * (2 * m + 3) * (a - b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.sin (e + f * x)) m * C * I.sin (e + f * x)) / (b * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 * (2 * m + 3) * (a - b * I.sin (e + f * x)))) hq2 ?_
  have hn4 : 2 * m + 3 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn6 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.root (-(a * d) / b + d * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : 2 * m + 3 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : a - b * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_01_04_02Rule010PowerOfLinearInSinTimesQuadraticBinomialInSinOverSqrtOfLinearInSinReduction_holds_real : rubi04_01_04_02Rule010PowerOfLinearInSinTimesQuadraticBinomialInSinOverSqrtOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_04_02Rule010PowerOfLinearInSinTimesQuadraticBinomialInSinOverSqrtOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_04_02Rule010PowerOfLinearInSinTimesQuadraticBinomialInSinOverSqrtOfLinearInSinReduction_holds_complex : rubi04_01_04_02Rule010PowerOfLinearInSinTimesQuadraticBinomialInSinOverSqrtOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_04_02Rule010PowerOfLinearInSinTimesQuadraticBinomialInSinOverSqrtOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_04_02Rule009PowerOfLinearInSinTimesQuadraticInSinOverSqrtOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule009PowerOfLinearInSinTimesQuadraticInSinOverSqrtOfLinearInSinReduction.conditions rubi04_01_04_02Rule009PowerOfLinearInSinTimesQuadraticInSinOverSqrtOfLinearInSinReduction.body rubi04_01_04_02Rule009PowerOfLinearInSinTimesQuadraticInSinOverSqrtOfLinearInSinReduction.result rubi04_01_04_02Rule009PowerOfLinearInSinTimesQuadraticInSinOverSqrtOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule009PowerOfLinearInSinTimesQuadraticInSinOverSqrtOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule009PowerOfLinearInSinTimesQuadraticInSinOverSqrtOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A, env "B" = B, env "C" = C, env "c" = c, env "d" = d at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H7, H8, H9⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H8 H9
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.sin (e + f * x)) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : 2 * m + 3 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 2 (by decide) Ho1' Ho1' (by push_cast; linear_combination (1) * h0)) (fun Ho1' => (by norm_num : (2 : 𝕜) ≠ 0) (by linear_combination h0 - (2) * Ho1'))
  have hn3 : b * f * (2 * m + 3) * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show b * f * (2 * m + 3) * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 = b * f * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 * (2 * m + 3) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H2)) (H9)) (hn2)
  refine ⟨⟨H7, H8, H9⟩, ⟨⟨hp1.1, H8, hn3⟩, fun _ => hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * C * (2 * a * m + 3 * a - 2 * b * m * I.sin (e + f * x) - b * I.sin (e + f * x)))) / (I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 * (2 * m + 3) * (a - b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.sin (e + f * x)) m * C * I.sin (e + f * x)) / (b * I.root (-(a * d) / b + d * I.sin (e + f * x)) 2 * (2 * m + 3) * (a - b * I.sin (e + f * x)))) hq2 ?_
  have hn4 : 2 * m + 3 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn6 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.root (-(a * d) / b + d * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : 2 * m + 3 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : a - b * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_01_04_02Rule009PowerOfLinearInSinTimesQuadraticInSinOverSqrtOfLinearInSinReduction_holds_real : rubi04_01_04_02Rule009PowerOfLinearInSinTimesQuadraticInSinOverSqrtOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_04_02Rule009PowerOfLinearInSinTimesQuadraticInSinOverSqrtOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_04_02Rule009PowerOfLinearInSinTimesQuadraticInSinOverSqrtOfLinearInSinReduction_holds_complex : rubi04_01_04_02Rule009PowerOfLinearInSinTimesQuadraticInSinOverSqrtOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_04_02Rule009PowerOfLinearInSinTimesQuadraticInSinOverSqrtOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
