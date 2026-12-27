module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules015To029WithPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction` where the denominators of the result are not zero. -/
def rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate : CalculusRule := {rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction with
  id := rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.id ++ "Nondegenerate"
  conditions := rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))
      (.int 0)]}

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.conditions rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.body
        rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.result rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨H1, H2, H3, Hg1, -, -, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp4.1, H11⟩, ⟨⟨⟨H10, hp1.1⟩, mul_ne_zero (mul_ne_zero (H6) (H5)) (H9)⟩, mul_ne_zero (H6)
      (H9)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * C * (a * d * n + a * d + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x)))) / (d *
      (m + n + 2) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_real : rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_complex : rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_01_04_02Rule022TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_04_02Rule025ThreeTrigPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule025ThreeTrigPowersExpansion.conditions rubi04_01_04_02Rule025ThreeTrigPowersExpansion.body rubi04_01_04_02Rule025ThreeTrigPowersExpansion.result rubi04_01_04_02Rule025ThreeTrigPowersExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule025ThreeTrigPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "a" = a,
      env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H9
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true] at H11 ⊢
  have hn1 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H11 (by
      linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h)
  refine ⟨⟨⟨hr1, H10, hn1⟩, ⟨Or.inr hp1.1, H10⟩, H11⟩, ⟨pow_ne_zero _ (H7), pow_ne_zero _ (H7)⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * X1) + X2 ^ 2) + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_04_02Rule025ThreeTrigPowersExpansion_holds_real : rubi04_01_04_02Rule025ThreeTrigPowersExpansion.HoldsForAllExponents .real := rubi04_01_04_02Rule025ThreeTrigPowersExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule025ThreeTrigPowersExpansion_holds_complex : rubi04_01_04_02Rule025ThreeTrigPowersExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_04_02Rule025ThreeTrigPowersExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion.conditions rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion.body rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion.result rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "a" = a, env "b" = b, env "d" = d at *
  have H6 := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H8
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H10 ⊢
  have H7 : d ≠ 0 := fun h => L.ne_zero_of_root_ne_zero H9
    (fun h' => H10 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h')) (by rw [h, zero_mul])
  refine ⟨⟨⟨H9, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨Or.inr hp1.1, H9⟩, H10⟩, ⟨mul_ne_zero (H6) (H7), H6⟩, ?_⟩
  have hn2 : I.root (d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h)
  have hn3 := L.ne_zero_of_root_ne_zero H9 hn2
  have hn4 : I.sin (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination d * h)
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H9
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (d * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : b = (-a + X2 ^ 2) / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  have hd_hs2 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : d = X3 ^ 2 / X1 := (eq_div_iff hd_hs2).2 (by linear_combination -hs2)
  have hq : -a + X2 ^ 2 ≠ 0 := fun h => hc (by rw [h, zero_div])
  generalize eD1 : a + (-a + X2 ^ 2) / X1 * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion_holds_real : rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion.HoldsForAllExponents .real := rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion_holds_complex : rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_04_02Rule023QuadraticInSinOverProductOfThreeHalvesPowerOfLinearInSinAndSqrtSinExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule024ThreeTrigPowersExpansion.conditions rubi04_01_04_02Rule024ThreeTrigPowersExpansion.body rubi04_01_04_02Rule024ThreeTrigPowersExpansion.result rubi04_01_04_02Rule024ThreeTrigPowersExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule024ThreeTrigPowersExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule024ThreeTrigPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "d" = d at *
  have H5 := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H7
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H9 ⊢
  have H6 : d ≠ 0 := fun h => L.ne_zero_of_root_ne_zero H8
    (fun h' => H9 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h')) (by rw [h, zero_mul])
  refine ⟨⟨⟨H8, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))⟩, ⟨Or.inr hp1.1, H8⟩, H9⟩, ⟨mul_ne_zero (H5) (H6), H5⟩, ?_⟩
  have hn2 : I.root (d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h)
  have hn3 := L.ne_zero_of_root_ne_zero H8 hn2
  have hn4 : I.sin (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination d * h)
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (d * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : b = (-a + X2 ^ 2) / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  have hd_hs2 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : d = X3 ^ 2 / X1 := (eq_div_iff hd_hs2).2 (by linear_combination -hs2)
  have hq : -a + X2 ^ 2 ≠ 0 := fun h => hc (by rw [h, zero_div])
  generalize eD1 : a + (-a + X2 ^ 2) / X1 * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_real : rubi04_01_04_02Rule024ThreeTrigPowersExpansion.HoldsForAllExponents .real := rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_complex : rubi04_01_04_02Rule024ThreeTrigPowersExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
