module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
public import OSR.Toolkit.MonomialPower
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_02Rule007OneOverTwoThreeHalvesPowersOfLinearClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule007OneOverTwoThreeHalvesPowersOfLinearClosedForm.conditions rubi01_01_01_02Rule007OneOverTwoThreeHalvesPowersOfLinearClosedForm.body rubi01_01_01_02Rule007OneOverTwoThreeHalvesPowersOfLinearClosedForm.result rubi01_01_01_02Rule007OneOverTwoThreeHalvesPowersOfLinearClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule007OneOverTwoThreeHalvesPowersOfLinearClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule007OneOverTwoThreeHalvesPowersOfLinearClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  replace H3 := H3.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  replace H4 := H4.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H3 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := -(b * c) / d + b * x) (e := 3 * 2⁻¹) (r := I.root (-(b * c) / d + b * x) 2 * (-(b * c) / d + b * x)) 1 H3
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hr2 := L.root_of_half _ _ 2 H4 (by push_cast; ring)
  have hp2 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := 3 * 2⁻¹) (r := I.root (c + d * x) 2 * (c + d * x)) 1 H4
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true] at H5 ⊢
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
    rw [show -(b * c) / d + b * x = b * ((-c + d * x) / d) by (field_simp <;> ring), h, zero_mul])
  have hn2 : -(b * c) / d * c * I.root (-(b * c) / d + b * x) 2 * I.root (c + d * x) 2 ≠ 0 := by
    rw [show -(b * c) / d * c * I.root (-(b * c) / d + b * x) 2 * I.root (c + d * x) 2 = ((-1) * b * I.root (-(b * c) / d + b * x) 2 * I.root (c + d * x) 2 * c ^ 2) / (d) by (generalize I.root (c + d * x) 2 = X2 at *; generalize I.root (-(b * c) / d + b * x) 2 = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H3)))) ((L.root_ne_zero hr2 (L.pow.ne_zero _ _ H4)))) (pow_ne_zero _ H1)) (H2)
  refine ⟨⟨⟨⟨hr1, hr2⟩, hn2⟩, fun _ => (L.pow.ne_zero _ _ H3), fun _ => (L.pow.ne_zero _ _ H4)⟩, ?_⟩
  have hx1 : I.root (-(b * c) / d + b * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H3))
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H4))
  have hx3 : -(b * c) / d + b * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hx4 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize I.root (-(b * c) / d + b * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize eD1 : -(b * c) / d + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_01_02Rule007OneOverTwoThreeHalvesPowersOfLinearClosedForm_holds_real : rubi01_01_01_02Rule007OneOverTwoThreeHalvesPowersOfLinearClosedForm.HoldsForAllExponents .real := (rubi01_01_01_02Rule007OneOverTwoThreeHalvesPowersOfLinearClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_01_02Rule007OneOverTwoThreeHalvesPowersOfLinearClosedForm_holds_complex : rubi01_01_01_02Rule007OneOverTwoThreeHalvesPowersOfLinearClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_01_02Rule007OneOverTwoThreeHalvesPowersOfLinearClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_01_01_02Rule016TwoLinearPowersClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule016TwoLinearPowersClosedForm.conditions rubi01_01_01_02Rule016TwoLinearPowersClosedForm.body rubi01_01_01_02Rule016TwoLinearPowersClosedForm.result rubi01_01_01_02Rule016TwoLinearPowersClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule016TwoLinearPowersClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule016TwoLinearPowersClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, H1, H2⟩ := hc
  obtain rfl : m = -n - 2 := by linear_combination hq1
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - 2) + 1) (r := P.pow (a + b * x) (-n - 2) * (a + b * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x) (e := (-n - 2) + 1 + -1) (r := P.pow (a + b * x) (-n - 2)) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H2 (by linear_combination h)
  have hn3 : (b * c + -1 * a * d) * ((-n - 2) + 1) ≠ 0 := by
    rw [show (b * c + -1 * a * d) * ((-n - 2) + 1) = (n + 1) * (a * d - b * c) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : (-n - 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n - 2) = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : (-n - 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_02Rule016TwoLinearPowersClosedForm_holds_real : rubi01_01_01_02Rule016TwoLinearPowersClosedForm.HoldsForAllExponents .real := (rubi01_01_01_02Rule016TwoLinearPowersClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_01_02Rule016TwoLinearPowersClosedForm_holds_complex : rubi01_01_01_02Rule016TwoLinearPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_01_02Rule016TwoLinearPowersClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_01_01_02Rule018TwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule018TwoLinearPowersReduction.conditions rubi01_01_01_02Rule018TwoLinearPowersReduction.body rubi01_01_01_02Rule018TwoLinearPowersReduction.result rubi01_01_01_02Rule018TwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule018TwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule018TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, H1, H2⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain rfl : m = n + 1 := by linear_combination hq2
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hn1 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
    rw [show -(b * c) / d + b * x = (-c + d * x) * (b / d) by (field_simp <;> ring), h, zero_mul])
  have hn2 : -c + d * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
    rw [show -(b * c) / d + b * x = b * ((-c + d * x) / d) by (field_simp <;> ring), h, zero_mul])
  have hm1 : PowerHasValue P (-(b * c) / d * c + b * d * x ^ 2) (n + 1) (P.pow (c + d * x) n * (c + d * x) * P.pow (-(b * c) / d + b * x) (n + 1)) := (Mo.mul hp1 (PowerHasValue.of H3)).congr (by have hz0 : -c + d * x ≠ 0 := hn2; have hz1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H4); have hz2 : d ≠ 0 := H1; have hz3 : b ≠ 0 := hn3; first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := -(b * c) / d * c + b * d * x ^ 2) (e := n + 1) (r := P.pow (c + d * x) n * (c + d * x) * P.pow (-(b * c) / d + b * x) (n + 1)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := -(b * c) / d * c + b * d * x ^ 2) (e := (n + 1) + -1) (r := P.pow (c + d * x) n * (c + d * x) * P.pow (-(b * c) / d + b * x) (n + 1) * (-(b * c) / d * c + b * d * x ^ 2)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := -(b * c) / d * c + b * d * x ^ 2) (e := n) (r := P.pow (c + d * x) n * (c + d * x) * P.pow (-(b * c) / d + b * x) (n + 1) * (-(b * c) / d * c + b * d * x ^ 2)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨hp4.1, ⟨hp2.1, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)⟩, ?_⟩
  have hn5 : -(b * c) / d * c + b * d * x ^ 2 ≠ 0 := by
    rw [show -(b * c) / d * c + b * d * x ^ 2 = (b * (-c + d * x) * (c + d * x)) / (d) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (hn3) (hn1)) ((L.pow.ne_zero _ _ H4))) (H1)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (-(b * c) / d + b * x) (n + 1) = X2 at *
  generalize eD1 : -(b * c) / d * c + b * d * x ^ 2 = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_01_02Rule018TwoLinearPowersReduction_holds_real : rubi01_01_01_02Rule018TwoLinearPowersReduction.HoldsForAllExponents .real := rubi01_01_01_02Rule018TwoLinearPowersReduction_holds_of_laws InterpretationLaws.real .real

end

end OSR.Rubi
