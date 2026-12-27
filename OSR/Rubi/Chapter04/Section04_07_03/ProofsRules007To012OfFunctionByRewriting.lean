module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_03.StatedRules001To024
public import OSR.Toolkit.MonomialPower
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_03Rule007FunctionTimesSinPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule007FunctionTimesSinPowerRewriting.conditions rubi04_07_03Rule007FunctionTimesSinPowerRewriting.body rubi04_07_03Rule007FunctionTimesSinPowerRewriting.result rubi04_07_03Rule007FunctionTimesSinPowerRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_03Rule007FunctionTimesSinPowerRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_03Rule007FunctionTimesSinPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by linear_combination I.sin (a + b * x) * h)
  have hc1 : PowerHasValue P (c ^ 2) m _ := (PowerHasValue.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hn4 : I.sin (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by linear_combination c * h)
  have hm1 : PowerHasValue P (c * (I.sin (a + b * x))⁻¹) m ((P.pow (c * I.sin (a + b * x)) m)⁻¹ * P.pow
      (c ^ 2) m) := (Mo.mul (Mo.inv (PowerHasValue.of hF)) hc1).congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : I.sin (a + b * x) ≠ 0 := hn4; first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := c * (I.sin (a + b * x))⁻¹) (e := m) (r := (P.pow (c * I.sin
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * (I.sin (a + b * x))⁻¹) (e := m + -1) (r := (P.pow (c * I.sin
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m * (c * (I.sin (a + b * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := c * I.sin (a + b * x)) (e := m + -1) (r := P.pow (c * I.sin
      (a + b * x)) m * (c * I.sin (a + b * x))⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨(L.fn.csc_of _ hn4), hp1.1⟩, mul_ne_zero (inv_ne_zero ((L.pow_ne hF)))
      ((L.pow_ne hc1.1))⟩, ⟨⟨⟨(L.fn.csc_of _ hn4), hp1.1⟩, hF⟩, fun _ => FunctionHasDerivativeAt.csc L.fn
      (L.fn.csc_of _ hn4) rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (c ^ 2) m _ := (PowerHasValue.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hm2 : PowerHasValue P (c ^ 2) m (P.pow (c ^ 2) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := c ^ 2) (e := m) (r := P.pow (c ^ 2) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c ^ 2) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.sin (a + b * x)) m ≠ 0 := (L.pow_ne hF)
  generalize I.sin (a + b * x) = X1 at *
  generalize P.pow (c * X1) m = X2 at *
  generalize P.pow (c ^ 2) m = X3 at *
  generalize I.cos (a + b * x) = X4 at *
  field_simp
  ring

theorem rubi04_07_03Rule007FunctionTimesSinPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule007FunctionTimesSinPowerRewriting.heads rubi04_07_03Rule007FunctionTimesSinPowerRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule007FunctionTimesSinPowerRewriting.heads], fun E _ => rubi04_07_03Rule007FunctionTimesSinPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule008FunctionTimesCosPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule008FunctionTimesCosPowerRewriting.conditions rubi04_07_03Rule008FunctionTimesCosPowerRewriting.body rubi04_07_03Rule008FunctionTimesCosPowerRewriting.result rubi04_07_03Rule008FunctionTimesCosPowerRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_03Rule008FunctionTimesCosPowerRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_03Rule008FunctionTimesCosPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by linear_combination I.cos (a + b * x) * h)
  have hc1 : PowerHasValue P (c ^ 2) m _ := (PowerHasValue.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hn4 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by linear_combination c * h)
  have hm1 : PowerHasValue P (c * (I.cos (a + b * x))⁻¹) m ((P.pow (c * I.cos (a + b * x)) m)⁻¹ * P.pow
      (c ^ 2) m) := (Mo.mul (Mo.inv (PowerHasValue.of hF)) hc1).congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : I.cos (a + b * x) ≠ 0 := hn4; first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := c * (I.cos (a + b * x))⁻¹) (e := m) (r := (P.pow (c * I.cos
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.cos (a + b * x)) (e := m + -1) (r := P.pow (c * I.cos
      (a + b * x)) m * (c * I.cos (a + b * x))⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c * (I.cos (a + b * x))⁻¹) (e := m + -1) (r := (P.pow (c * I.cos
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m * (c * (I.cos (a + b * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨(L.fn.sec_of _ hn4), hp1.1⟩, mul_ne_zero (inv_ne_zero ((L.pow_ne hF)))
      ((L.pow_ne hc1.1))⟩, ⟨⟨hF, (L.fn.sec_of _ hn4), hp1.1⟩, fun _ => FunctionHasDerivativeAt.sec L.fn
      (L.fn.sec_of _ hn4) rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (c ^ 2) m _ := (PowerHasValue.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hm2 : PowerHasValue P (c ^ 2) m (P.pow (c ^ 2) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := c ^ 2) (e := m) (r := P.pow (c ^ 2) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c ^ 2) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.cos (a + b * x)) m ≠ 0 := (L.pow_ne hF)
  generalize I.cos (a + b * x) = X1 at *
  generalize P.pow (c * X1) m = X2 at *
  generalize P.pow (c ^ 2) m = X3 at *
  generalize I.sin (a + b * x) = X4 at *
  field_simp
  ring

theorem rubi04_07_03Rule008FunctionTimesCosPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule008FunctionTimesCosPowerRewriting.heads rubi04_07_03Rule008FunctionTimesCosPowerRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule008FunctionTimesCosPowerRewriting.heads], fun E _ => rubi04_07_03Rule008FunctionTimesCosPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting.conditions rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting.body rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting.result rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .sec (a + b * x)) (e := n + -1 * 1) (r := P.pow (c * I.fn .sec
      (a + b * x)) n * (c * I.fn .sec (a + b * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (c * I.fn .sec (a + b * x)) n * B * u)) (L.fn.cos_eq_inv_sec
      (a + b * x)) ?_
  have hx1 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.cos (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting.heads rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting.heads], fun E _ => rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting.heads rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting.heads], fun E _ => rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting.conditions rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting.body rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting.result rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .csc (a + b * x)) (e := n + -1 * 1) (r := P.pow (c * I.fn .csc
      (a + b * x)) n * (c * I.fn .csc (a + b * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (c * I.fn .csc (a + b * x)) n * B * u)) (L.fn.sin_csc
      (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.sin (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting.heads rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting.heads], fun E _ => rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting.heads rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting.heads], fun E _ => rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
