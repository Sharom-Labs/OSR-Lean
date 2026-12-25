module

public import OSR.Rubi.Chapter04.Section04_07_01.StatedRules001To026
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_01Rule009FunctionTimesSecPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule009FunctionTimesSecPowerRewriting.conditions rubi04_07_01Rule009FunctionTimesSecPowerRewriting.body rubi04_07_01Rule009FunctionTimesSecPowerRewriting.result rubi04_07_01Rule009FunctionTimesSecPowerRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_01Rule009FunctionTimesSecPowerRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_01Rule009FunctionTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .sec (a + b * x) * h)
  have hc1 : PowerHasValue P (c ^ 2) m _ := (PowerHasValue.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hm1 : PowerHasValue P (c * I.cos (a + b * x)) m ((P.pow (c * I.fn .sec (a + b * x)) m)⁻¹ * P.pow
      (c ^ 2) m) := (Mo.mul (Mo.inv (PowerHasValue.of H2)) hc1).congr (by
      have hz0 : c ≠ 0 := hn1; simp only [L.fn.sec_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := c * I.cos (a + b * x)) (e := m) (r := (P.pow (c * I.fn .sec
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.fn .sec (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .sec
      (a + b * x)) m * (c * I.fn .sec (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c * I.cos (a + b * x)) (e := m + -1) (r := (P.pow (c * I.fn .sec
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m * (c * I.cos (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp1.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H2))) ((L.pow_ne hc1.1))⟩, ⟨⟨⟨H1, H2⟩,
      hp1.1⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub (P.pow (c ^ 2) m * b * m * ψ) (L.fn.tan_eq_sin_mul_sec (a + b * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (c ^ 2) m * b * m * I.fn .sec (a + b * x) * I.sin
      (a + b * x) * ψ) / I.cos (a + b * x)) (L.fn.cos_eq_inv_sec (a + b * x)) ?_
  have hc2 : PowerHasValue P (c ^ 2) m _ := (PowerHasValue.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hm2 : PowerHasValue P (c ^ 2) m (P.pow (c ^ 2) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := c ^ 2) (e := m) (r := P.pow (c ^ 2) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c ^ 2) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.fn .sec (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ H1)
  have hx4 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize P.pow (c * X1) m = X2 at *
  generalize I.cos (a + b * x) = X3 at *
  generalize P.pow (c ^ 2) m = X4 at *
  generalize I.tan (a + b * x) = X5 at *
  generalize I.sin (a + b * x) = X6 at *
  field_simp
  ring

theorem rubi04_07_01Rule009FunctionTimesSecPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule009FunctionTimesSecPowerRewriting.heads rubi04_07_01Rule009FunctionTimesSecPowerRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_01Rule009FunctionTimesSecPowerRewriting.heads], fun E _ => rubi04_07_01Rule009FunctionTimesSecPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule010FunctionTimesCscPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule010FunctionTimesCscPowerRewriting.conditions rubi04_07_01Rule010FunctionTimesCscPowerRewriting.body rubi04_07_01Rule010FunctionTimesCscPowerRewriting.result rubi04_07_01Rule010FunctionTimesCscPowerRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_01Rule010FunctionTimesCscPowerRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_01Rule010FunctionTimesCscPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .csc (a + b * x) * h)
  have hc1 : PowerHasValue P (c ^ 2) m _ := (PowerHasValue.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hm1 : PowerHasValue P (c * I.sin (a + b * x)) m ((P.pow (c * I.fn .csc (a + b * x)) m)⁻¹ * P.pow
      (c ^ 2) m) := (Mo.mul (Mo.inv (PowerHasValue.of H2)) hc1).congr (by
      have hz0 : c ≠ 0 := hn1; simp only [L.fn.csc_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := c * I.sin (a + b * x)) (e := m) (r := (P.pow (c * I.fn .csc
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.fn .csc (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .csc
      (a + b * x)) m * (c * I.fn .csc (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c * I.sin (a + b * x)) (e := m + -1) (r := (P.pow (c * I.fn .csc
      (a + b * x)) m)⁻¹ * P.pow (c ^ 2) m * (c * I.sin (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp1.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H2))) ((L.pow_ne hc1.1))⟩, ⟨⟨⟨H1, H2⟩,
      hp1.1⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (c ^ 2) m * b * m * ψ)) (L.fn.cot_csc (a + b * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (c ^ 2) m * b * I.cos (a + b * x) * I.fn .csc
      (a + b * x) * m * ψ)) / I.sin (a + b * x)) (L.fn.sin_csc (a + b * x)) ?_
  have hc2 : PowerHasValue P (c ^ 2) m _ := (PowerHasValue.of (Mo.sq m (u := c) hn1)).congr (by
      first | ring1 | (field_simp <;> ring))
  have hm2 : PowerHasValue P (c ^ 2) m (P.pow (c ^ 2) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := c ^ 2) (e := m) (r := P.pow (c ^ 2) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c ^ 2) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.fn .csc (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  have hx4 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ H1)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize P.pow (c * X1) m = X2 at *
  generalize I.sin (a + b * x) = X3 at *
  generalize P.pow (c ^ 2) m = X4 at *
  generalize I.fn .cot (a + b * x) = X5 at *
  generalize I.cos (a + b * x) = X6 at *
  field_simp
  ring

theorem rubi04_07_01Rule010FunctionTimesCscPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule010FunctionTimesCscPowerRewriting.heads rubi04_07_01Rule010FunctionTimesCscPowerRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_01Rule010FunctionTimesCscPowerRewriting.heads], fun E _ => rubi04_07_01Rule010FunctionTimesCscPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate : CalculusRule := { rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewriting with
  id := rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0)), .or (.int (.var "m")) (.nint
      (.var "n"))] }

noncomputable def rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewriting.heads

theorem rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate.conditions rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate.body
        rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate.result rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate, rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hl1 : P.powDefined (d * I.sin (a + b * x)) m := Mo.powDefined_of_powDefined_not_int L.pow H3 Ho2
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination I.tan (a + b * x) * h)
  have hc1 : PowerHasValue P (c) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hn3 : I.sin (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  have hn5 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.sin (a + b * x) * h)
  have hm1 : PowerHasValue P (d * I.cos (a + b * x)) m ((P.pow (c * I.tan (a + b * x)) m)⁻¹ * (P.pow
      (d * I.sin (a + b * x)) m * P.pow c m)) := (Mo.mul (Mo.inv (PowerHasValue.of H2)) (Mo.mul
      (PowerHasValue.of hl1) hc1)).congr (by
      have hz0 : I.sin (a + b * x) ≠ 0 := hn3; have hz1 : d ≠ 0 := hn5; have hz2 : c ≠ 0 :=
        hn1; simp only [L.fn.tan_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.cos (a + b * x)) (e := m) (r := (P.pow (c * I.tan
      (a + b * x)) m)⁻¹ * (P.pow (d * I.sin (a + b * x)) m * P.pow c m)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.tan (a + b * x)) (e := m + -1) (r := P.pow (c * I.tan
      (a + b * x)) m * (c * I.tan (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.cos (a + b * x)) (e := m + -1) (r := (P.pow (c * I.tan
      (a + b * x)) m)⁻¹ * (P.pow (d * I.sin (a + b * x)) m * P.pow c m) * (d * I.cos
      (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * I.sin (a + b * x)) (e := m + -1) (r := P.pow (d * I.sin
      (a + b * x)) m * (d * I.sin (a + b * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.sin (a + b * x)) (e := m + n) (r := P.pow (d * I.sin
      (a + b * x)) n * P.pow (d * I.sin (a + b * x)) m) 1 1 0 H3 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, hp1.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H2))) (mul_ne_zero ((L.pow_ne hl1))
      ((L.pow_ne hc1.1)))⟩, ⟨⟨⟨⟨H1, H2⟩, hp1.1⟩, hl1, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow c m * b * m * ψ * (I.cos (a + b * x) - I.sin (a + b * x) * I.tan
      (a + b * x)))) / (I.sin (a + b * x) * I.tan (a + b * x))) (L.fn.tan_eq (a + b * x)) ?_
  have hsd1 := S.scale (c) (c * I.tan (a + b * x)) _ Ho1 hn1 H2
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H2
  have hx1 : P.pow (c * I.tan (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx2 : P.pow c m ≠ 0 := (L.pow_ne hc1.1)
  have hx3 : P.pow (d * I.sin (a + b * x)) m ≠ 0 := (L.pow_ne hl1)
  have hx4 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H1)
  have hn9 : I.tan (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination c * h)
  generalize I.tan (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize I.cos (a + b * x) = X5 at *
  generalize P.pow (d * X2) m = X6 at *
  generalize P.pow c m = X7 at *
  generalize X7 = X8 at *
  field_simp
  ring

theorem rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate.heads
    rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate.heads, rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewriting.heads],
        fun E _ => rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)
        (MonomialLaws.realWithHeads E)⟩

def rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate : CalculusRule := { rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewriting with
  id := rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.nint (.var "n")), .or (.int (.var "m")) (.gt (.var "c")
      (.int 0))] }

noncomputable def rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewriting.heads

theorem rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate.conditions rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate.body
        rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate.result rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate, rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hl1 : P.powDefined (d * I.cos (a + b * x)) m := Mo.powDefined_of_powDefined_not_int L.pow H3 Ho1
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.cos (a + b * x) * h)
  have hn3 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  have hm1 : PowerHasValue P (d * I.cos (a + b * x)) m (P.pow (d * I.cos (a + b * x)) m) :=
      (PowerHasValue.of hl1).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.cos (a + b * x) ≠ 0 := hn3; first | ring1 |
        (field_simp <;> ring))
  have hn5 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination I.tan (a + b * x) * h)
  have hn6 : 1 / c ≠ 0 := by
    rw [show 1 / c = (1) / (c) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn5)
  have hc1 : PowerHasValue P (1 / c) m _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / c) hn6 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn5
  have hn11 : I.tan (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination c * h)
  have hn12 : I.sin (a + b * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn11
  have hm2 : PowerHasValue P (d * I.sin (a + b * x)) m (P.pow (c * I.tan (a + b * x)) m * (P.pow
      (d * I.cos (a + b * x)) m * P.pow (1 / c) m)) := (Mo.mul (PowerHasValue.of H2) (Mo.mul
      (PowerHasValue.of hm1.1) hc1)).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.cos (a + b * x) ≠ 0 := hn3; have hz2 : c ≠ 0 :=
        hn5; have hz3 : I.sin (a + b * x) ≠ 0 := hn12; simp only [L.fn.tan_eq]; first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.sin (a + b * x)) (e := m) (r := P.pow (c * I.tan (a + b * x)) m *
      (P.pow (d * I.cos (a + b * x)) m * P.pow (1 / c) m)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.tan (a + b * x)) (e := m + -1) (r := P.pow (c * I.tan
      (a + b * x)) m * (c * I.tan (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.cos (a + b * x)) (e := m + -1) (r := P.pow (d * I.cos
      (a + b * x)) m * (d * I.cos (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * I.sin (a + b * x)) (e := m + -1) (r := P.pow (c * I.tan
      (a + b * x)) m * (P.pow (d * I.cos (a + b * x)) m * P.pow (1 / c) m) * (d * I.sin
      (a + b * x))⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.cos (a + b * x)) (e := m + -1 * n) (r := P.pow (d * I.cos
      (a + b * x)) m * (P.pow (d * I.cos (a + b * x)) n)⁻¹) 1 (-1) 0 hm1.1 H3
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp1.1, hp5.1, mul_ne_zero ((L.pow_ne hl1)) (inv_ne_zero ((L.pow_ne H3)))⟩, ⟨⟨⟨⟨H1, H2⟩,
      hm1.1⟩, hp1.1, mul_ne_zero ((L.pow_ne H2)) (mul_ne_zero ((L.pow_ne hl1))
      ((L.pow_ne hc1.1)))⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((-(b * m * ψ * (I.cos (a + b * x) - I.sin (a + b * x) * I.tan
      (a + b * x)))) / (P.pow (1 / c) m * I.sin (a + b * x) * I.tan (a + b * x))) (L.fn.tan_eq
      (a + b * x)) ?_
  have hc2 : PowerHasValue P (1 / c) m _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / c) hn6 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn5
  have hm3 : PowerHasValue P (1 / c) m (P.pow (1 / c) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn5; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := 1 / c) (e := m) (r := P.pow (1 / c) m) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / c) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.tan (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (d * I.cos (a + b * x)) m ≠ 0 := (L.pow_ne hl1)
  have hx4 : P.pow (d * I.cos (a + b * x)) n ≠ 0 := (L.pow_ne H3)
  generalize I.tan (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (d * X2) m = X5 at *
  generalize I.sin (a + b * x) = X6 at *
  generalize P.pow (1 / c) m = X7 at *
  field_simp
  ring

theorem rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate.heads
    rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate.heads, rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewriting.heads],
        fun E _ => rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)⟩

def rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate : CalculusRule := { rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewriting with
  id := rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.nint (.var "n")), .or (.int (.var "m")) (.gt (.var "c")
      (.int 0))] }

noncomputable def rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewriting.heads

theorem rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate.conditions rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate.body
        rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate.result rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate, rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hl1 : P.powDefined (d * I.sin (a + b * x)) m := Mo.powDefined_of_powDefined_not_int L.pow H3 Ho1
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.sin (a + b * x) * h)
  have hn3 : I.sin (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  have hm1 : PowerHasValue P (d * I.sin (a + b * x)) m (P.pow (d * I.sin (a + b * x)) m) :=
      (PowerHasValue.of hl1).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.sin (a + b * x) ≠ 0 := hn3; first | ring1 |
        (field_simp <;> ring))
  have hn5 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .cot (a + b * x) * h)
  have hn6 : 1 / c ≠ 0 := by
    rw [show 1 / c = (1) / (c) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn5)
  have hc1 : PowerHasValue P (1 / c) m _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / c) hn6 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn5
  have hn10 : I.fn .cot (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2)
      (by linear_combination c * h)
  have hn11 : I.cos (a + b * x) ≠ 0 := L.fn.cos_ne_zero_of_cot_ne_zero hn10
  have hm2 : PowerHasValue P (d * I.cos (a + b * x)) m (P.pow (c * I.fn .cot (a + b * x)) m * (P.pow
      (d * I.sin (a + b * x)) m * P.pow (1 / c) m)) := (Mo.mul (PowerHasValue.of H2) (Mo.mul
      (PowerHasValue.of hm1.1) hc1)).congr (by
      have hz0 : I.sin (a + b * x) ≠ 0 := hn3; have hz1 : d ≠ 0 := hn1; have hz2 : I.cos
        (a + b * x) ≠ 0 := hn11; have hz3 : c ≠ 0 := hn5; simp only [L.fn.cot_eq]; first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.cos (a + b * x)) (e := m) (r := P.pow (c * I.fn .cot
      (a + b * x)) m * (P.pow (d * I.sin (a + b * x)) m * P.pow (1 / c) m)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.fn .cot (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .cot
      (a + b * x)) m * (c * I.fn .cot (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.sin (a + b * x)) (e := m + -1) (r := P.pow (d * I.sin
      (a + b * x)) m * (d * I.sin (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * I.cos (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .cot
      (a + b * x)) m * (P.pow (d * I.sin (a + b * x)) m * P.pow (1 / c) m) * (d * I.cos
      (a + b * x))⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.sin (a + b * x)) (e := m + -1 * n) (r := P.pow (d * I.sin
      (a + b * x)) m * (P.pow (d * I.sin (a + b * x)) n)⁻¹) 1 (-1) 0 hm1.1 H3
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp1.1, hp5.1, mul_ne_zero ((L.pow_ne hl1)) (inv_ne_zero ((L.pow_ne H3)))⟩, ⟨⟨⟨⟨H1, H2⟩,
      hm1.1⟩, hp1.1, mul_ne_zero ((L.pow_ne H2)) (mul_ne_zero ((L.pow_ne hl1))
      ((L.pow_ne hc1.1)))⟩, fun _ => FunctionHasDerivativeAt.cot L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((-(b * m * ψ * (I.cos (a + b * x) * I.fn .cot (a + b * x) - I.sin
      (a + b * x)))) / (P.pow (1 / c) m * I.cos (a + b * x) * I.fn .cot (a + b * x))) (L.fn.cot_eq
      (a + b * x)) ?_
  have hc2 : PowerHasValue P (1 / c) m _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / c) hn6 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn5
  have hm3 : PowerHasValue P (1 / c) m (P.pow (1 / c) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn5; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := 1 / c) (e := m) (r := P.pow (1 / c) m) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / c) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.fn .cot (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (d * I.sin (a + b * x)) m ≠ 0 := (L.pow_ne hl1)
  have hx4 : P.pow (d * I.sin (a + b * x)) n ≠ 0 := (L.pow_ne H3)
  generalize I.fn .cot (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (d * X2) m = X5 at *
  generalize I.cos (a + b * x) = X6 at *
  generalize P.pow (1 / c) m = X7 at *
  field_simp
  ring

theorem rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate.heads
    rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate.heads, rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewriting.heads],
        fun E _ => rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)⟩

def rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate : CalculusRule := { rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewriting with
  id := rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0)), .or (.int (.var "m")) (.nint
      (.var "n"))] }

noncomputable def rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewriting.heads

theorem rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate.conditions rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate.body
        rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate.result rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate, rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hl1 : P.powDefined (d * I.cos (a + b * x)) m := Mo.powDefined_of_powDefined_not_int L.pow H3 Ho2
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .cot (a + b * x) * h)
  have hc1 : PowerHasValue P (c) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.cos (a + b * x) * h)
  have hn5 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  have hm1 : PowerHasValue P (d * I.sin (a + b * x)) m ((P.pow (c * I.fn .cot (a + b * x)) m)⁻¹ * (P.pow
      (d * I.cos (a + b * x)) m * P.pow c m)) := (Mo.mul (Mo.inv (PowerHasValue.of H2)) (Mo.mul
      (PowerHasValue.of hl1) hc1)).congr (by
      have hz0 : d ≠ 0 := hn3; have hz1 : I.cos (a + b * x) ≠ 0 := hn5; have hz2 : c ≠ 0 :=
        hn1; simp only [L.fn.cot_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.sin (a + b * x)) (e := m) (r := (P.pow (c * I.fn .cot
      (a + b * x)) m)⁻¹ * (P.pow (d * I.cos (a + b * x)) m * P.pow c m)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.fn .cot (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .cot
      (a + b * x)) m * (c * I.fn .cot (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.sin (a + b * x)) (e := m + -1) (r := (P.pow (c * I.fn .cot
      (a + b * x)) m)⁻¹ * (P.pow (d * I.cos (a + b * x)) m * P.pow c m) * (d * I.sin
      (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * I.cos (a + b * x)) (e := m + -1) (r := P.pow (d * I.cos
      (a + b * x)) m * (d * I.cos (a + b * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.cos (a + b * x)) (e := m + n) (r := P.pow (d * I.cos
      (a + b * x)) n * P.pow (d * I.cos (a + b * x)) m) 1 1 0 H3 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, hp1.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H2))) (mul_ne_zero ((L.pow_ne hl1))
      ((L.pow_ne hc1.1)))⟩, ⟨⟨⟨⟨H1, H2⟩, hp1.1⟩, hl1, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.cot L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow c m * b * m * ψ * (I.cos (a + b * x) * I.fn .cot
      (a + b * x) - I.sin (a + b * x)))) / (I.cos (a + b * x) * I.fn .cot (a + b * x)))
      (L.fn.cot_eq (a + b * x)) ?_
  have hsd1 := S.scale (c) (c * I.fn .cot (a + b * x)) _ Ho1 hn1 H2
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H2
  have hx1 : P.pow (c * I.fn .cot (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx2 : P.pow (d * I.cos (a + b * x)) m ≠ 0 := (L.pow_ne hl1)
  have hx3 : P.pow c m ≠ 0 := (L.pow_ne hc1.1)
  have hn9 : I.fn .cot (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2)
      (by linear_combination c * h)
  have hx4 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H1)
  generalize I.fn .cot (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize I.sin (a + b * x) = X5 at *
  generalize P.pow (d * X2) m = X6 at *
  generalize P.pow c m = X7 at *
  generalize X7 = X8 at *
  field_simp
  ring

theorem rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate.heads
    rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate.heads, rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewriting.heads],
        fun E _ => rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)
        (MonomialLaws.realWithHeads E)⟩

def rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingNondegenerate : CalculusRule := { rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting with
  id := rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.app2 .mul (.var "c") (.var "d")) (.int 0))] }

noncomputable def rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting.heads

theorem rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingNondegenerate.conditions rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingNondegenerate.body
        rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingNondegenerate.result rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingNondegenerate, rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have Ho1 := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .sec (a + b * x) * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.cos (a + b * x) * h)
  have hn3 : c * d ≠ 0 := by
    rw [show c * d = c * d by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hc1 : PowerHasValue P (c * d) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hn5 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  have hm1 : PowerHasValue P (d * I.cos (a + b * x)) m ((P.pow (c * I.fn .sec (a + b * x)) m)⁻¹ * P.pow
      (c * d) m) := (Mo.mul (Mo.inv (PowerHasValue.of H2)) hc1).congr (by
      have hz0 : d ≠ 0 := hn2; have hz1 : I.cos (a + b * x) ≠ 0 := hn5; have hz2 : c ≠ 0 :=
        hn1; simp only [L.fn.sec_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.cos (a + b * x)) (e := m) (r := (P.pow (c * I.fn .sec
      (a + b * x)) m)⁻¹ * P.pow (c * d) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.fn .sec (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .sec
      (a + b * x)) m * (c * I.fn .sec (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.cos (a + b * x)) (e := m + -1) (r := (P.pow (c * I.fn .sec
      (a + b * x)) m)⁻¹ * P.pow (c * d) m * (d * I.cos (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.cos (a + b * x)) (e := n + -1 * m) (r := P.pow (d * I.cos
      (a + b * x)) n * ((P.pow (c * I.fn .sec (a + b * x)) m)⁻¹ * P.pow (c * d) m)⁻¹) 1
      (-1) 0 H3 hm1.1
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨hp4.1, ⟨⟨⟨H1, H2⟩, hp1.1⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub (P.pow (c * d) m * b * m * ψ) (L.fn.tan_eq_sin_mul_sec (a + b * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (c * d) m * b * m * I.fn .sec (a + b * x) * I.sin
      (a + b * x) * ψ) / I.cos (a + b * x)) (L.fn.cos_eq_inv_sec (a + b * x)) ?_
  have hc2 : PowerHasValue P (c * d) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm2 : PowerHasValue P (c * d) m (P.pow (c * d) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : d ≠ 0 := hn2; first | ring1 | (field_simp <;> ring))
  have hp5 := L.shift (v := c * d) (e := m) (r := P.pow (c * d) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c * d) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.fn .sec (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (c * d) m = X5 at *
  generalize I.tan (a + b * x) = X6 at *
  generalize I.sin (a + b * x) = X7 at *
  field_simp
  ring

theorem rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingNondegenerate.heads
    rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingNondegenerate.heads, rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting.heads],
        fun E _ => rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.conditions rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.body rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.result rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.sin (a + b * x)) (e := n + -1 * 1) (r := P.pow (c * I.sin
      (a + b * x)) n * (c * I.sin (a + b * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨hp1.1, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.sin (a + b * x)) n * B * I.fn .csc
      (a + b * x) * u)) / I.sin (a + b * x)) (L.fn.sin_csc (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H7)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ H7)
  generalize I.sin (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .csc (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.heads rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.heads], fun E _ => rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.heads rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.heads], fun E _ => rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.conditions rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.body rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.result rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.cos (a + b * x)) (e := n + -1 * 1) (r := P.pow (c * I.cos
      (a + b * x)) n * (c * I.cos (a + b * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨hp1.1, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.cos (a + b * x)) n * B * I.fn .sec
      (a + b * x) * u)) / I.cos (a + b * x)) (L.fn.cos_eq_inv_sec (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ H7)
  have hx2 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H7)
  generalize I.cos (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .sec (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.heads rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.heads], fun E _ => rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.heads rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.heads], fun E _ => rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule013FunctionTimesLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.conditions rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.body rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.result rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule013FunctionTimesLinearInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule013FunctionTimesLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨(L.fn.csc_ne _ hF), ?_⟩
  refine eq_of_eq_add_mul_sub ((-(B * I.fn .csc (a + b * x) * u)) / I.sin (a + b * x)) (L.fn.sin_csc
      (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero hF)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ hF)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_01Rule013FunctionTimesLinearInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.heads rubi04_07_01Rule013FunctionTimesLinearInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.heads], fun E _ => rubi04_07_01Rule013FunctionTimesLinearInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule013FunctionTimesLinearInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.heads rubi04_07_01Rule013FunctionTimesLinearInCscRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.heads], fun E _ => rubi04_07_01Rule013FunctionTimesLinearInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule014FunctionTimesLinearInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.conditions rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.body rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.result rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule014FunctionTimesLinearInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule014FunctionTimesLinearInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨(L.fn.sec_ne _ hF), ?_⟩
  refine eq_of_eq_add_mul_sub ((-(B * I.fn .sec (a + b * x) * u)) / I.cos (a + b * x)) (L.fn.cos_eq_inv_sec
      (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ hF)
  have hx2 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero hF)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_01Rule014FunctionTimesLinearInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.heads rubi04_07_01Rule014FunctionTimesLinearInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.heads], fun E _ => rubi04_07_01Rule014FunctionTimesLinearInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule014FunctionTimesLinearInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.heads rubi04_07_01Rule014FunctionTimesLinearInSecRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.heads], fun E _ => rubi04_07_01Rule014FunctionTimesLinearInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.conditions rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.body rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.result rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B,
      env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := c * I.sin (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.sin
      (a + b * x)) n * ((c * I.sin (a + b * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨hp1.1, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.sin (a + b * x)) n * I.fn .csc (a + b * x) * u *
      (B * I.sin (a + b * x) + C * I.fn .csc (a + b * x) * I.sin (a + b * x) + C))) / I.sin
      (a + b * x) ^ 2) (L.fn.sin_csc (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H7)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ H7)
  generalize I.sin (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .csc (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.heads rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.heads], fun E _ => rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.heads rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.heads], fun E _ => rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.conditions rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.body rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.result rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "B" = B,
      env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := c * I.cos (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.cos
      (a + b * x)) n * ((c * I.cos (a + b * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨hp1.1, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.cos (a + b * x)) n * I.fn .sec (a + b * x) * u *
      (B * I.cos (a + b * x) + C * I.cos (a + b * x) * I.fn .sec (a + b * x) + C))) / I.cos
      (a + b * x) ^ 2) (L.fn.cos_eq_inv_sec (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ H7)
  have hx2 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H7)
  generalize I.cos (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .sec (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.heads rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.heads], fun E _ => rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.heads rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.heads], fun E _ => rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting.conditions rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting.body rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting.result rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.sin (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.sin
      (a + b * x)) n * ((c * I.sin (a + b * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨hp1.1, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.sin (a + b * x)) n * C * I.fn .csc (a + b * x) * u *
      (I.fn .csc (a + b * x) * I.sin (a + b * x) + 1))) / I.sin (a + b * x) ^ 2) (L.fn.sin_csc
      (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H7)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ H7)
  generalize I.sin (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .csc (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting.heads rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting.heads], fun E _ => rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting.heads rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting.heads], fun E _ => rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting.conditions rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting.body rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting.result rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.cos (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.cos
      (a + b * x)) n * ((c * I.cos (a + b * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨hp1.1, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.cos (a + b * x)) n * C * I.fn .sec (a + b * x) * u *
      (I.cos (a + b * x) * I.fn .sec (a + b * x) + 1))) / I.cos (a + b * x) ^ 2) (L.fn.cos_eq_inv_sec
      (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ H7)
  have hx2 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H7)
  generalize I.cos (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.fn .sec (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting.heads rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting.heads], fun E _ => rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting.heads rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting.heads], fun E _ => rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting.conditions rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting.body rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting.result rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨pow_ne_zero _ ((L.fn.csc_ne _ H4)), ?_⟩
  refine eq_of_eq_add_mul_sub ((-(I.fn .csc (a + b * x) * u * (B * I.sin (a + b * x) + C * I.fn .csc
      (a + b * x) * I.sin (a + b * x) + C))) / I.sin (a + b * x) ^ 2) (L.fn.sin_csc (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H4)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ H4)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting.heads rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting.heads], fun E _ => rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting.heads rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting.heads], fun E _ => rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting.conditions rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting.body rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting.result rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨pow_ne_zero _ ((L.fn.sec_ne _ H4)), ?_⟩
  refine eq_of_eq_add_mul_sub ((-(I.fn .sec (a + b * x) * u * (B * I.cos (a + b * x) + C * I.cos
      (a + b * x) * I.fn .sec (a + b * x) + C))) / I.cos (a + b * x) ^ 2) (L.fn.cos_eq_inv_sec
      (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ H4)
  have hx2 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H4)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting.heads rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting.heads], fun E _ => rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting.heads rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting.heads], fun E _ => rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.conditions rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.body rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.result rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨pow_ne_zero _ ((L.fn.csc_ne _ hF)), ?_⟩
  refine eq_of_eq_add_mul_sub ((-(C * I.fn .csc (a + b * x) * u * (I.fn .csc (a + b * x) * I.sin
      (a + b * x) + 1))) / I.sin (a + b * x) ^ 2) (L.fn.sin_csc (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero hF)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ hF)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.heads rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.heads], fun E _ => rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.heads rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.heads], fun E _ => rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.conditions rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.body rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.result rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨pow_ne_zero _ ((L.fn.sec_ne _ hF)), ?_⟩
  refine eq_of_eq_add_mul_sub ((-(C * I.fn .sec (a + b * x) * u * (I.cos (a + b * x) * I.fn .sec
      (a + b * x) + 1))) / I.cos (a + b * x) ^ 2) (L.fn.cos_eq_inv_sec (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ hF)
  have hx2 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero hF)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.heads rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.heads], fun E _ => rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.heads rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.heads], fun E _ => rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.conditions rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.body rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.result rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨(L.fn.csc_ne _ hF), ?_⟩
  refine eq_of_eq_add_mul_sub ((-(C * I.fn .csc (a + b * x) * u)) / I.sin (a + b * x)) (L.fn.sin_csc
      (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero hF)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ hF)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.fn .csc (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.heads rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.heads], fun E _ => rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.heads rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.heads], fun E _ => rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.conditions rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.body rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.result rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨(L.fn.sec_ne _ hF), ?_⟩
  refine eq_of_eq_add_mul_sub ((-(C * I.fn .sec (a + b * x) * u)) / I.cos (a + b * x)) (L.fn.cos_eq_inv_sec
      (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ hF)
  have hx2 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero hF)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.fn .sec (a + b * x) = X2 at *
  field_simp
  ring

theorem rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.heads rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.heads], fun E _ => rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.heads rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.heads], fun E _ => rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.conditions rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.body rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.result rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "a" = a, env "b" = b, env "n" = n, env "B" = B, env "n1" = n1,
      env "C" = C, env "n2" = n2 at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨rfl, rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := I.sin (a + b * x)) (e := n + 1) (r := P.pow (I.sin
      (a + b * x)) n * I.sin (a + b * x)) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.sin (a + b * x)) (e := n + 2) (r := P.pow (I.sin
      (a + b * x)) n * I.sin (a + b * x) ^ 2) 1 2 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨H8, ?_⟩
  ring

theorem rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.heads rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.heads], fun E _ => rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.heads rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.heads], fun E _ => rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
