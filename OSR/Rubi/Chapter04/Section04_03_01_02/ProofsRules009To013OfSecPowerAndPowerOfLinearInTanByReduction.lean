module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction.conditions rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction.body rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction.result rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (-1) * 2 * n + 2 * (k1 : 𝕜) + 2 := by linear_combination 2 * hi1
  have hv1 : n - 2 * (k1 : 𝕜) - 1 ≠ 0 := fun h => Ho1 (by
      exact ⟨2 * k1 + 1, by push_cast; linear_combination h⟩)
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (-1) * 2 * n + 2 * (k1 : 𝕜) + 2 + -1)
      (r := P.pow (d * I.fn .sec (e + f * x)) ((-1) * 2 * n + 2 * (k1 : 𝕜) + 2) * (d * I.fn .sec
      (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) n * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : f * ((-1) * 2 * n + 2 * (k1 : 𝕜) + 2 + n + -1 * 1) ≠ 0 := by
    rw [show f * ((-1) * 2 * n + 2 * (k1 : 𝕜) + 2 + n + -1 * 1) = (-1) * f * (n - 2 *
        (k1 : 𝕜) - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hv1)
  have hn2 : (-1) * 2 * n + 2 * (k1 : 𝕜) + 2 + n + -1 * 1 ≠ 0 := fun h => hv1
      (by linear_combination -h)
  refine ⟨⟨⟨H6, H7⟩, H8, hp1.1⟩, ⟨⟨⟨⟨⟨H6, H7⟩, H8, hp1.1⟩, hn1⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      ((-1) * 2 * n + 2 * (k1 : 𝕜) + 2) * (n - 1))) / ((n - 2 * (k1 : 𝕜) - 1) * (a + b * I.tan
      (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  rw [show n - 2 * (k1 : 𝕜) - 1 = -1 * ((-1) * 2 * n + 2 * (k1 : 𝕜) + 2 + n + -1 * 1) by ring]
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) n = X3 at *
  generalize P.pow (d * X1) ((-1) * 2 * n + 2 * (k1 : 𝕜) + 2) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : (-1) * 2 * n + 2 * (k1 : 𝕜) + 2 + n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction_holds_complex : rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction.conditions rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction.body rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction.result rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, Hg1, Ho1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k2 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (k1 : 𝕜) / 2 + 2) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .sec (e + f * x)) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 1 2 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * f * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show a * f * ((k1 : 𝕜) / 2) = (a * f * (k1 : 𝕜)) / (2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)) (by norm_num)
  have hn3 : (k1 : 𝕜) / 2 * d ^ 2 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 * d ^ 2 = ((k1 : 𝕜) * d ^ 2) / (2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (pow_ne_zero _ H1)) (by norm_num)
  refine ⟨⟨⟨H5, hp3.1⟩, H7, hp4.1⟩, ⟨⟨⟨⟨⟨H5, H6⟩, H7, H8⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H5 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * P.pow (d * I.fn .sec
      (e + f * x)) ((k1 : 𝕜) / 2) * b ^ 2 * ((k1 : 𝕜) + (k2 : 𝕜))) / (a * (k1 : 𝕜) * (a + b * I.tan
      (e + f * x)))) (L.fn.tan_sq_sec (L.fn.sec_ne _ H5)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * P.pow (d * I.fn .sec
      (e + f * x)) ((k1 : 𝕜) / 2) * (I.fn .sec (e + f * x) ^ 2 * (k1 : 𝕜) + I.fn .sec
      (e + f * x) ^ 2 * (k2 : 𝕜) - (k1 : 𝕜))) / (a * (k1 : 𝕜) * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H5)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X3 at *
  generalize P.pow (a + b * X2) ((k2 : 𝕜) / 2) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction_holds_complex : rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction.conditions rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction.body rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction.result rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, Hg1, H1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 1 + -1) (r :=
      P.pow (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1
      (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H7, H8⟩, H9, hp1.1⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp1.1⟩, mul_ne_zero (H3) (H1)⟩, H1⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H9 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * P.pow (d * I.fn .sec
      (e + f * x)) ((k1 : 𝕜) / 2) * ((k2 : 𝕜) - 2)) / (((k1 : 𝕜) + (k2 : 𝕜) - 2) * (a + b * I.tan
      (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H7)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  rw [show (k1 : 𝕜) + (k2 : 𝕜) - 2 = 2 * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + -1 * 1) by ring]
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X3 at *
  generalize P.pow (a + b * X2) ((k2 : 𝕜) / 2) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction_holds_complex : rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
