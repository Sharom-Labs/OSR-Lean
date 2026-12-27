module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
public import OSR.Toolkit.QuadraticBinomialRuleCopies
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingCopy_holds_real_integer_exponents : rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingCopy.Holds .real := rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingCopy_holds_of_laws_integer_exponents FieldInterpretation.real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_01_02Rule023TwoLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_02Rule023TwoLinearPowersReduction with
  id := rubi01_01_01_02Rule023TwoLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_02Rule023TwoLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate.result rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate, rubi01_01_01_02Rule023TwoLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, -, -, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 2 := by linear_combination hi1
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := -n + (k1 : 𝕜) - 2 + 1) (r := P.pow (a + b
      * x) (-n + (k1 : 𝕜) - 2) * (a + b * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := -n + (k1 : 𝕜) - 2 + 1 + -1) (r := P.pow (a + b
      * x) (-n + (k1 : 𝕜) - 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n - (k1 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H6 (by linear_combination h)
  have hn3 : (b * c + -1 * a * d) * (-n + (k1 : 𝕜) - 2 + 1) ≠ 0 := by
    rw [show (b * c + -1 * a * d) * (-n + (k1 : 𝕜) - 2 + 1) = (n - (k1 : 𝕜) + 1) * (a * d - b
        * c) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : -n + (k1 : 𝕜) - 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n + (k1 : 𝕜) - 2) = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : -n + (k1 : 𝕜) - 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.conditions rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.body rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.result rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 9 4 (by decide) (by norm_num))
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := -(b * c) / d + b * x) (e := 5 * 4⁻¹) (r := P.pow (-(b * c) / d + b
      * x) (9 * 4⁻¹) * (-(b * c) / d + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c) / d + b * x) (e := 5 * 4⁻¹ + -1) (r := P.pow (-(b
      * c) / d + b * x) (9 * 4⁻¹) * ((-(b * c) / d + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := 1 * 4⁻¹ + -1) (r := P.pow (c + d * x) (1 * 4⁻¹)
      * (c + d * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, one_mul])
  have hp4 := L.shift (v := c + d * x) (e := 5 * 4⁻¹) (r := P.pow (c + d * x) (1 * 4⁻¹) * (c + d
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨Or.inr hp1.1, Or.inr hp4.1⟩,
      mul_ne_zero (mul_ne_zero ((L.pow_ne H5)) (inv_ne_zero ((L.pow.ne_zero _ _ H5)))) (mul_ne_zero
          ((L.pow_ne H6)) ((L.pow.ne_zero _ _ H6)))⟩, ⟨⟨⟨Or.inr hp1.1, Or.inr H6⟩, mul_ne_zero
          (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (mul_ne_zero ((L.pow_ne H5)) (inv_ne_zero
          ((L.pow.ne_zero _ _ H5))))) ((L.pow_ne H6))⟩, mul_ne_zero (by norm_num) (H2)⟩, ?_⟩
  have hx1 : P.pow (-(b * c) / d + b * x) (9 * 4⁻¹) ≠ 0 := (L.pow_ne H5)
  have hx2 : P.pow (c + d * x) (1 * 4⁻¹) ≠ 0 := (L.pow_ne H6)
  have hx3 : -(b * c) / d + b * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx4 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (c + d * x) (1 * 4⁻¹) = X1 at *
  generalize P.pow (-(b * c) / d + b * x) (9 * 4⁻¹) = X2 at *
  generalize eD1 : -(b * c) / d + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_real : rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_complex : rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.conditions rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.body rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.result rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 4 (by decide) (by norm_num))
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := -(b * c) / d + b * x) (e := 1 * 4⁻¹) (r := P.pow (-(b * c) / d + b
      * x) (5 * 4⁻¹) * (-(b * c) / d + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c) / d + b * x) (e := 1 * 4⁻¹ + -1) (r := P.pow (-(b
      * c) / d + b * x) (5 * 4⁻¹) * ((-(b * c) / d + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := 1 * 4⁻¹ + -1) (r := P.pow (c + d * x) (1 * 4⁻¹)
      * (c + d * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, one_mul])
  have hp4 := L.shift (v := c + d * x) (e := 5 * 4⁻¹) (r := P.pow (c + d * x) (1 * 4⁻¹) * (c + d
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨Or.inr H5, Or.inr hp4.1⟩,
      mul_ne_zero ((L.pow_ne H5)) (mul_ne_zero ((L.pow_ne H6)) ((L.pow.ne_zero _ _ H6)))⟩,
      ⟨⟨Or.inr hp1.1, Or.inr H6⟩,
      mul_ne_zero (mul_ne_zero (H2) (mul_ne_zero ((L.pow_ne H5)) (inv_ne_zero
          ((L.pow.ne_zero _ _ H5))))) ((L.pow_ne H6))⟩, ?_⟩
  have hx1 : P.pow (-(b * c) / d + b * x) (5 * 4⁻¹) ≠ 0 := (L.pow_ne H5)
  have hx2 : P.pow (c + d * x) (1 * 4⁻¹) ≠ 0 := (L.pow_ne H6)
  have hx3 : -(b * c) / d + b * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx4 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (c + d * x) (1 * 4⁻¹) = X1 at *
  generalize P.pow (-(b * c) / d + b * x) (5 * 4⁻¹) = X2 at *
  generalize eD1 : -(b * c) / d + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_real : rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_complex : rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_02Rule027TwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule027TwoLinearPowersReduction.conditions rubi01_01_01_02Rule027TwoLinearPowersReduction.body rubi01_01_01_02Rule027TwoLinearPowersReduction.result rubi01_01_01_02Rule027TwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule027TwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule027TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, ⟨k2, hi2⟩, Hg2, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : n = (k2 : 𝕜) - 1 / 2 := by linear_combination hi2
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H7 (by ring)
  have hz1 : b ^ (k1 - 1) = b ^ k1
      * b⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show -(b * c) / d + b * x = (-c + d * x) * (b / d) by (field_simp), h, zero_mul])
  have hz2 : (-c + d * x) ^ (k1 - 1) = (-c + d * x) ^ k1 * (-c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz3 : d ^ (1 - k1) = (d ^ k1)⁻¹
      * d := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (-(b * c) / d + b * x) ^ (k1 - 1) = b ^ k1 * b⁻¹ * ((-c + d * x) ^ k1 * (-c + d
      * x)⁻¹) * ((d ^ k1)⁻¹ * d) := by
    rw [show -(b * c) / d + b * x = b * (-c + d * x) * d ^ (-1 : ℤ) by (field_simp), mul_zpow,
        mul_zpow, ← zpow_mul d, show (-1 : ℤ) * (k1 - 1) = 1 - k1 by ring, hz1, hz2, hz3]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := -(b * c) / d + b * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (-(b
      * c) / d + b * x) 2 * (b ^ k1 * b⁻¹ * ((-c + d * x) ^ k1 * (-c + d * x)⁻¹) * ((d ^ k1)⁻¹
      * d))) (k1 - 1) H7
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k2 H8 (by ring)
  have hz4 : (c + d * x) ^ (k2 - 1) = (c + d * x) ^ k2 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (c + d * x) ^ (k2 - 1) = (c + d * x) ^ k2 * (c + d * x)⁻¹ := hz4
  have hp2 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k2 * (c + d * x)⁻¹)) (k2 - 1) H8
      (by push_cast; ring) (by rw [hb2])
  have hz5 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : (-(b * c) / d + b * x) ^ k1 = b ^ k1 * (-c + d * x) ^ k1 * (d ^ k1)⁻¹ := by
    rw [show -(b * c) / d + b * x = b * (-c + d * x) * d ^ (-1 : ℤ) by (field_simp), mul_zpow,
        mul_zpow, ← zpow_mul d, show (-1 : ℤ) * k1 = -k1 by ring, hz5]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(b * c) / d + b
      * x) (e := (k1 : 𝕜) - 1 / 2 + 1) (r := I.root (-(b * c) / d + b * x) 2 * (b ^ k1 * (-c + d
      * x) ^ k1 * (d ^ k1)⁻¹)) k1 (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H7))
      (by ring) (by rw [hb3])
  have hp4 := L.pow_eq_of_half_integer_exponent (v := -(b * c) / d + b
      * x) (e := (k1 : 𝕜) - 1 / 2 + 1 + -1) (r := I.root (-(b * c) / d + b * x) 2 * (b ^ k1 * b⁻¹
      * ((-c + d * x) ^ k1 * (-c + d * x)⁻¹) * ((d ^ k1)⁻¹
      * d))) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by rw [hb1])
  have hz6 : (c + d * x) ^ (k2 - 2) = (c + d * x) ^ k2 * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : (c + d * x) ^ (k2 - 2) = (c + d * x) ^ k2 * ((c + d * x) ^ 2)⁻¹ := hz6
  have hp5 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2 + -1) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k2 * ((c + d
      * x) ^ 2)⁻¹)) (k2 - 2) (L.root_pow _ _ hr2 (L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by rw [hb4])
  have hp6 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2 + -1 * 1) (r := I.root (c + d
      * x) 2 * ((c + d * x) ^ k2 * ((c + d
      * x) ^ 2)⁻¹)) (k2 - 2) (L.root_pow _ _ hr2 (L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by rw [hb4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (k1 : 𝕜) + (k2 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Hg1 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * ((k1 : 𝕜) - 1 / 2 + ((k2 : 𝕜) - 1 / 2) + 1) ≠ 0 := by
    rw [show b * ((k1 : 𝕜) - 1 / 2 + ((k2 : 𝕜) - 1 / 2) + 1) = b
        * ((k1 : 𝕜) + (k2 : 𝕜)) by (field_simp; ring)]
    exact mul_ne_zero (H2) (hn2)
  have hn4 : (k1 : 𝕜) - 1 / 2 + ((k2 : 𝕜) - 1 / 2) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨hp1.1, hp6.1⟩, ⟨⟨⟨hp3.1, hp2.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hn5 : -c + d * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.root (-(b * c) / d + b * x) 2 = X1 at *
  generalize b ^ k1 = X2 at *
  generalize (-c + d * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize I.root (c + d * x) 2 = X5 at *
  generalize (c + d * x) ^ k2 = X6 at *
  generalize eD1 : -c + d * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : (k1 : 𝕜) - 1 / 2 + ((k2 : 𝕜) - 1 / 2) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_01_02Rule027TwoLinearPowersReduction_holds_real : rubi01_01_01_02Rule027TwoLinearPowersReduction.HoldsForAllExponents .real := rubi01_01_01_02Rule027TwoLinearPowersReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_02Rule027TwoLinearPowersReduction_holds_complex : rubi01_01_01_02Rule027TwoLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_02Rule027TwoLinearPowersReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
