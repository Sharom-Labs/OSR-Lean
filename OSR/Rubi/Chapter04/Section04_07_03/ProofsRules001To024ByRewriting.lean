module

public import OSR.Rubi.Chapter04.Section04_07_03.StatedRules001To024
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.SubstitutionRule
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

def rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate : CalculusRule := { rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewriting with
  id := rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.app2 .mul (.var "c") (.var "d")) (.int 0))] }

noncomputable def rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewriting.heads

theorem rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate.conditions rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate.body
        rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate.result rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate, rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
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
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.sin (a + b * x) * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination I.fn .csc (a + b * x) * h)
  have hn3 : c * d ≠ 0 := by
    rw [show c * d = c * d by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hc1 : PowerHasValue P (c * d) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hn6 : I.sin (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination c * h)
  have hm1 : PowerHasValue P (d * I.fn .csc (a + b * x)) m ((P.pow (c * I.sin (a + b * x)) m)⁻¹ * P.pow
      (c * d) m) := (Mo.mul (Mo.inv (PowerHasValue.of H1)) hc1).congr (by
      have hz0 : d ≠ 0 := hn2; have hz1 : c ≠ 0 := hn1; have hz2 : I.sin (a + b * x) ≠ 0 :=
        hn6; simp only [L.fn.csc_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.fn .csc (a + b * x)) (e := m) (r := (P.pow (c * I.sin
      (a + b * x)) m)⁻¹ * P.pow (c * d) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.sin (a + b * x)) (e := m + -1) (r := P.pow (c * I.sin
      (a + b * x)) m * (c * I.sin (a + b * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (a + b * x)) (e := m + -1) (r := (P.pow (c * I.sin
      (a + b * x)) m)⁻¹ * P.pow (c * d) m * (d * I.fn .csc (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.fn .csc (a + b * x)) (e := n + -1 * m) (r := P.pow
      (d * I.fn .csc (a + b * x)) n * ((P.pow (c * I.sin (a + b * x)) m)⁻¹ * P.pow (c * d) m)⁻¹) 1
      (-1) 0 H3 hm1.1
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H2, hp4.1⟩, ⟨⟨H1, H2, hp1.1⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H2 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (c * d) m * b * m * ψ)) (L.fn.cot_csc (a + b * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * d) m * b * I.cos (a + b * x) * I.fn .csc
      (a + b * x) * m * ψ)) / I.sin (a + b * x)) (L.fn.sin_csc (a + b * x)) ?_
  have hc2 : PowerHasValue P (c * d) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm2 : PowerHasValue P (c * d) m (P.pow (c * d) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : d ≠ 0 := hn2; first | ring1 | (field_simp <;> ring))
  have hp5 := L.shift (v := c * d) (e := m) (r := P.pow (c * d) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c * d) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.sin (a + b * x)) m ≠ 0 := (L.pow_ne H1)
  have hx3 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H2)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.fn .csc (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (c * d) m = X5 at *
  generalize I.cos (a + b * x) = X6 at *
  generalize I.fn .cot (a + b * x) = X7 at *
  field_simp
  ring

theorem rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate.heads
    rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate.heads, rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewriting.heads],
        fun E _ => rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)⟩

def rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate : CalculusRule := { rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewriting with
  id := rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.app2 .mul (.var "c") (.var "d")) (.int 0))] }

noncomputable def rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewriting.heads

theorem rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate.conditions rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate.body
        rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate.result rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate, rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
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
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.cos (a + b * x) * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination I.fn .sec (a + b * x) * h)
  have hn3 : c * d ≠ 0 := by
    rw [show c * d = c * d by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hc1 : PowerHasValue P (c * d) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hn5 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination c * h)
  have hm1 : PowerHasValue P (d * I.fn .sec (a + b * x)) m ((P.pow (c * I.cos (a + b * x)) m)⁻¹ * P.pow
      (c * d) m) := (Mo.mul (Mo.inv (PowerHasValue.of H1)) hc1).congr (by
      have hz0 : d ≠ 0 := hn2; have hz1 : I.cos (a + b * x) ≠ 0 := hn5; have hz2 : c ≠ 0 :=
        hn1; simp only [L.fn.sec_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.fn .sec (a + b * x)) (e := m) (r := (P.pow (c * I.cos
      (a + b * x)) m)⁻¹ * P.pow (c * d) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.cos (a + b * x)) (e := m + -1) (r := P.pow (c * I.cos
      (a + b * x)) m * (c * I.cos (a + b * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .sec (a + b * x)) (e := m + -1) (r := (P.pow (c * I.cos
      (a + b * x)) m)⁻¹ * P.pow (c * d) m * (d * I.fn .sec (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.fn .sec (a + b * x)) (e := n + -1 * m) (r := P.pow
      (d * I.fn .sec (a + b * x)) n * ((P.pow (c * I.cos (a + b * x)) m)⁻¹ * P.pow (c * d) m)⁻¹) 1
      (-1) 0 H3 hm1.1
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H2, hp4.1⟩, ⟨⟨H1, H2, hp1.1⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H2 rfl⟩, fun ψ => ?_⟩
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
  have hx1 : P.pow (c * I.cos (a + b * x)) m ≠ 0 := (L.pow_ne H1)
  have hx2 : P.pow (c * d) m ≠ 0 := (L.pow_ne hc1.1)
  have hx3 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H2)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.fn .sec (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (c * d) m = X5 at *
  generalize I.sin (a + b * x) = X6 at *
  generalize I.tan (a + b * x) = X7 at *
  field_simp
  ring

theorem rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate.heads
    rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate.heads, rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewriting.heads],
        fun E _ => rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)⟩

def rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate : CalculusRule := { rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewriting with
  id := rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0)), .or (.int (.var "m")) (.nint
      (.var "n"))] }

noncomputable def rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewriting.heads

theorem rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate.conditions rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate.body
        rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate.result rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate, rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hl1 : P.powDefined (d * (I.cos (a + b * x))⁻¹) m := Mo.powDefined_of_powDefined_not_int L.pow H4 Ho2
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H1)
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹) = c * (I.sin (a + b * x) / I.cos
        (a + b * x)) by
        (generalize I.sin (a + b * x) = X2 at *; generalize I.cos
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hc1 : PowerHasValue P (c) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show d * (I.cos (a + b * x))⁻¹ = d * (1 / I.cos (a + b * x)) by
        (generalize I.cos (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn6 : I.sin (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹) = I.sin (a + b * x) * (c / I.cos
        (a + b * x)) by
        (generalize I.sin (a + b * x) = X2 at *; generalize I.cos
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hm1 : PowerHasValue P (d * (I.sin (a + b * x))⁻¹) m ((P.pow (c * (I.sin (a + b * x) * (I.cos
      (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.cos (a + b * x))⁻¹) m * P.pow c m)) := (Mo.mul (Mo.inv
      (PowerHasValue.of H2)) (Mo.mul (PowerHasValue.of hl1) hc1)).congr (by
      have hz0 : d ≠ 0 := hn3; have hz1 : I.cos (a + b * x) ≠ 0 :=
        (L.fn.tan_ne _ H1); have hz2 : c ≠ 0 := hn1; have hz3 : I.sin (a + b * x) ≠ 0 :=
        hn6; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m) (r := (P.pow (c * (I.sin
      (a + b * x) * (I.cos (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.cos
      (a + b * x))⁻¹) m * P.pow c m)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) (e := m + -1) (r :=
      P.pow (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) m * (c * (I.sin (a + b * x) * (I.cos
      (a + b * x))⁻¹))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m + -1) (r := (P.pow (c * (I.sin
      (a + b * x) * (I.cos (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.cos
      (a + b * x))⁻¹) m * P.pow c m) * (d * (I.sin (a + b * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m + -1) (r := P.pow (d * (I.cos
      (a + b * x))⁻¹) m * (d * (I.cos (a + b * x))⁻¹)⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := d * (I.cos (a + b * x))⁻¹) (e := m + n) (r := P.pow (d * (I.cos
      (a + b * x))⁻¹) n * P.pow (d * (I.cos (a + b * x))⁻¹) m) 1 1 0 H4 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H3, hp5.1⟩, ⟨(L.fn.csc_of _ hn6), hp1.1⟩, mul_ne_zero (inv_ne_zero ((L.pow_ne H2)))
      (mul_ne_zero ((L.pow_ne hl1)) ((L.pow_ne hc1.1)))⟩, ⟨⟨⟨⟨H1, H2⟩, (L.fn.csc_of _ hn6), hp1.1⟩,
      ⟨H3, hl1⟩, (L.pow_ne hl1)⟩, ⟨fun _ => FunctionHasDerivativeAt.tan L.fn H1 rfl, fun _ => FunctionHasDerivativeAt.csc L.fn
      (L.fn.csc_of _ hn6) rfl⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hsd1 := S.scale (c) (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) _ Ho1 hn1 H2
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H2
  have hx2 : P.pow (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow c m ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (d * (I.cos (a + b * x))⁻¹) m ≠ 0 := (L.pow_ne hl1)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (d * X1⁻¹) n = X4 at *
  generalize P.pow (d * X1⁻¹) m = X5 at *
  generalize P.pow c m = X6 at *
  generalize X6 = X7 at *
  field_simp
  ring

theorem rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate.heads
    rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate.heads, rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewriting.heads],
        fun E _ => rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)
        (MonomialLaws.realWithHeads E)⟩

def rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingNondegenerate : CalculusRule := { rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewriting with
  id := rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.nint (.var "n")), .or (.int (.var "m")) (.gt (.var "c")
      (.int 0))] }

noncomputable def rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewriting.heads

theorem rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingNondegenerate.conditions rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingNondegenerate.body
        rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingNondegenerate.result rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingNondegenerate, rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hl1 : P.powDefined (d * (I.sin (a + b * x))⁻¹) m := Mo.powDefined_of_powDefined_not_int L.pow H4 Ho1
  have hx1 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ H3)
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show d * (I.sin (a + b * x))⁻¹ = d * (1 / I.sin (a + b * x)) by
        (generalize I.sin (a + b * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hm1 : PowerHasValue P (d * (I.sin (a + b * x))⁻¹) m (P.pow (d * (I.sin (a + b * x))⁻¹) m) :=
      (PowerHasValue.of hl1).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.sin (a + b * x) ≠ 0 :=
        (L.fn.csc_ne _ H3); first | ring1 | (field_simp <;> ring))
  have hx2 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H1)
  have hn3 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹) = c * (I.sin (a + b * x) / I.cos
        (a + b * x)) by
        (generalize I.sin (a + b * x) = X2 at *; generalize I.cos
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn4 : 1 / c ≠ 0 := by
    rw [show 1 / c = (1) / (c) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn3)
  have hc1 : PowerHasValue P (1 / c) m _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / c) hn4 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm2 : PowerHasValue P (d * (I.cos (a + b * x))⁻¹) m (P.pow (c * (I.sin (a + b * x) * (I.cos
      (a + b * x))⁻¹)) m * (P.pow (d * (I.sin (a + b * x))⁻¹) m * P.pow (1 / c) m)) := (Mo.mul
      (PowerHasValue.of H2) (Mo.mul (PowerHasValue.of hm1.1) hc1)).congr (by
      have hz0 : I.sin (a + b * x) ≠ 0 := (L.fn.csc_ne _ H3); have hz1 : d ≠ 0 :=
        hn1; have hz2 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H1); have hz3 : c ≠ 0 :=
        hn3; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m) (r := P.pow (c * (I.sin
      (a + b * x) * (I.cos (a + b * x))⁻¹)) m * (P.pow (d * (I.sin (a + b * x))⁻¹) m * P.pow
      (1 / c) m)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) (e := m + -1) (r :=
      P.pow (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) m * (c * (I.sin (a + b * x) * (I.cos
      (a + b * x))⁻¹))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m + -1) (r := P.pow (d * (I.sin
      (a + b * x))⁻¹) m * (d * (I.sin (a + b * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m + -1) (r := P.pow (c * (I.sin
      (a + b * x) * (I.cos (a + b * x))⁻¹)) m * (P.pow (d * (I.sin (a + b * x))⁻¹) m * P.pow
      (1 / c) m) * (d * (I.cos (a + b * x))⁻¹)⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := d * (I.sin (a + b * x))⁻¹) (e := m + -1 * n) (r := P.pow (d * (I.sin
      (a + b * x))⁻¹) m * (P.pow (d * (I.sin (a + b * x))⁻¹) n)⁻¹) 1 (-1) 0 hm1.1 H4
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨(L.fn.sec_of _ (L.fn.tan_ne _ H1)), hp1.1⟩, ⟨H3, hp5.1⟩, mul_ne_zero ((L.pow_ne hl1))
      (inv_ne_zero ((L.pow_ne H4)))⟩, ⟨⟨⟨⟨H1, H2⟩, H3, hm1.1⟩, ⟨(L.fn.sec_of _ (L.fn.tan_ne _ H1)),
      hp1.1⟩, mul_ne_zero ((L.pow_ne H2)) (mul_ne_zero ((L.pow_ne hl1)) ((L.pow_ne hc1.1)))⟩,
      ⟨fun _ => FunctionHasDerivativeAt.tan L.fn H1 rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H3 rfl⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ (L.fn.tan_ne _ H1)) rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (1 / c) m _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / c) hn4 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm3 : PowerHasValue P (1 / c) m (P.pow (1 / c) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn3; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := 1 / c) (e := m) (r := P.pow (1 / c) m) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx3 : P.pow (1 / c) m ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (c * (I.sin (a + b * x) * (I.cos (a + b * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx5 : P.pow (d * (I.sin (a + b * x))⁻¹) m ≠ 0 := (L.pow_ne hl1)
  have hx6 : P.pow (d * (I.sin (a + b * x))⁻¹) n ≠ 0 := (L.pow_ne H4)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (d * X2⁻¹) n = X4 at *
  generalize P.pow (d * X2⁻¹) m = X5 at *
  generalize P.pow (1 / c) m = X6 at *
  field_simp
  ring

theorem rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingNondegenerate.heads
    rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingNondegenerate.heads, rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewriting.heads],
        fun E _ => rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)⟩

def rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate : CalculusRule := { rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting with
  id := rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.nint (.var "n")), .or (.int (.var "m")) (.gt (.var "c")
      (.int 0))] }

noncomputable def rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting.heads

theorem rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate.conditions rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate.body
        rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate.result rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate, rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hl1 : P.powDefined (d * (I.cos (a + b * x))⁻¹) m := Mo.powDefined_of_powDefined_not_int L.pow H4 Ho1
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ H3)
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show d * (I.cos (a + b * x))⁻¹ = d * (1 / I.cos (a + b * x)) by
        (generalize I.cos (a + b * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hm1 : PowerHasValue P (d * (I.cos (a + b * x))⁻¹) m (P.pow (d * (I.cos (a + b * x))⁻¹) m) :=
      (PowerHasValue.of hl1).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.cos (a + b * x) ≠ 0 :=
        (L.fn.sec_ne _ H3); first | ring1 | (field_simp <;> ring))
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H1)
  have hn3 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹) = c * (I.cos (a + b * x) / I.sin
        (a + b * x)) by
        (generalize I.cos (a + b * x) = X2 at *; generalize I.sin
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn4 : 1 / c ≠ 0 := by
    rw [show 1 / c = (1) / (c) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn3)
  have hc1 : PowerHasValue P (1 / c) m _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / c) hn4 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm2 : PowerHasValue P (d * (I.sin (a + b * x))⁻¹) m (P.pow (c * (I.cos (a + b * x) * (I.sin
      (a + b * x))⁻¹)) m * (P.pow (d * (I.cos (a + b * x))⁻¹) m * P.pow (1 / c) m)) := (Mo.mul
      (PowerHasValue.of H2) (Mo.mul (PowerHasValue.of hm1.1) hc1)).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.cos (a + b * x) ≠ 0 :=
        (L.fn.sec_ne _ H3); have hz2 : c ≠ 0 := hn3; have hz3 : I.sin (a + b * x) ≠ 0 :=
        (L.fn.cot_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m) (r := P.pow (c * (I.cos
      (a + b * x) * (I.sin (a + b * x))⁻¹)) m * (P.pow (d * (I.cos (a + b * x))⁻¹) m * P.pow
      (1 / c) m)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) (e := m + -1) (r :=
      P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m * (c * (I.cos (a + b * x) * (I.sin
      (a + b * x))⁻¹))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m + -1) (r := P.pow (d * (I.cos
      (a + b * x))⁻¹) m * (d * (I.cos (a + b * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m + -1) (r := P.pow (c * (I.cos
      (a + b * x) * (I.sin (a + b * x))⁻¹)) m * (P.pow (d * (I.cos (a + b * x))⁻¹) m * P.pow
      (1 / c) m) * (d * (I.sin (a + b * x))⁻¹)⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := d * (I.cos (a + b * x))⁻¹) (e := m + -1 * n) (r := P.pow (d * (I.cos
      (a + b * x))⁻¹) m * (P.pow (d * (I.cos (a + b * x))⁻¹) n)⁻¹) 1 (-1) 0 hm1.1 H4
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨(L.fn.csc_of _ (L.fn.cot_ne _ H1)), hp1.1⟩, ⟨H3, hp5.1⟩, mul_ne_zero ((L.pow_ne hl1))
      (inv_ne_zero ((L.pow_ne H4)))⟩, ⟨⟨⟨⟨H1, H2⟩, H3, hm1.1⟩, ⟨(L.fn.csc_of _ (L.fn.cot_ne _ H1)),
      hp1.1⟩, mul_ne_zero ((L.pow_ne H2)) (mul_ne_zero ((L.pow_ne hl1)) ((L.pow_ne hc1.1)))⟩,
      ⟨fun _ => FunctionHasDerivativeAt.cot L.fn H1 rfl, fun _ => FunctionHasDerivativeAt.sec L.fn H3 rfl⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ (L.fn.cot_ne _ H1)) rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (1 / c) m _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / c) hn4 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm3 : PowerHasValue P (1 / c) m (P.pow (1 / c) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn3; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := 1 / c) (e := m) (r := P.pow (1 / c) m) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx3 : P.pow (1 / c) m ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx5 : P.pow (d * (I.cos (a + b * x))⁻¹) m ≠ 0 := (L.pow_ne hl1)
  have hx6 : P.pow (d * (I.cos (a + b * x))⁻¹) n ≠ 0 := (L.pow_ne H4)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (d * X2⁻¹) n = X4 at *
  generalize P.pow (d * X2⁻¹) m = X5 at *
  generalize P.pow (1 / c) m = X6 at *
  field_simp
  ring

theorem rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate.heads
    rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate.heads, rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting.heads],
        fun E _ => rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)⟩

def rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate : CalculusRule := { rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting with
  id := rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0)), .or (.int (.var "m")) (.nint
      (.var "n"))] }

noncomputable def rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting.heads

theorem rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate.conditions rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate.body
        rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate.result rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate, rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hl1 : P.powDefined (d * (I.sin (a + b * x))⁻¹) m := Mo.powDefined_of_powDefined_not_int L.pow H4 Ho2
  have hx1 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H1)
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹) = c * (I.cos (a + b * x) / I.sin
        (a + b * x)) by
        (generalize I.cos (a + b * x) = X2 at *; generalize I.sin
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hc1 : PowerHasValue P (c) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show d * (I.sin (a + b * x))⁻¹ = d * (1 / I.sin (a + b * x)) by
        (generalize I.sin (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹) = I.cos (a + b * x) * (c / I.sin
        (a + b * x)) by
        (generalize I.cos (a + b * x) = X2 at *; generalize I.sin
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hm1 : PowerHasValue P (d * (I.cos (a + b * x))⁻¹) m ((P.pow (c * (I.cos (a + b * x) * (I.sin
      (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.sin (a + b * x))⁻¹) m * P.pow c m)) := (Mo.mul (Mo.inv
      (PowerHasValue.of H2)) (Mo.mul (PowerHasValue.of hl1) hc1)).congr (by
      have hz0 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H1); have hz1 : d ≠ 0 :=
        hn3; have hz2 : I.cos (a + b * x) ≠ 0 := hn5; have hz3 : c ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m) (r := (P.pow (c * (I.cos
      (a + b * x) * (I.sin (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.sin
      (a + b * x))⁻¹) m * P.pow c m)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) (e := m + -1) (r :=
      P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m * (c * (I.cos (a + b * x) * (I.sin
      (a + b * x))⁻¹))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m + -1) (r := (P.pow (c * (I.cos
      (a + b * x) * (I.sin (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.sin
      (a + b * x))⁻¹) m * P.pow c m) * (d * (I.cos (a + b * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m + -1) (r := P.pow (d * (I.sin
      (a + b * x))⁻¹) m * (d * (I.sin (a + b * x))⁻¹)⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := d * (I.sin (a + b * x))⁻¹) (e := m + n) (r := P.pow (d * (I.sin
      (a + b * x))⁻¹) n * P.pow (d * (I.sin (a + b * x))⁻¹) m) 1 1 0 H4 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H3, hp5.1⟩, ⟨(L.fn.sec_of _ hn5), hp1.1⟩, mul_ne_zero (inv_ne_zero ((L.pow_ne H2)))
      (mul_ne_zero ((L.pow_ne hl1)) ((L.pow_ne hc1.1)))⟩, ⟨⟨⟨⟨H1, H2⟩, (L.fn.sec_of _ hn5), hp1.1⟩,
      ⟨H3, hl1⟩, (L.pow_ne hl1)⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn H1 rfl, fun _ => FunctionHasDerivativeAt.sec L.fn
      (L.fn.sec_of _ hn5) rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hsd1 := S.scale (c) (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) _ Ho1 hn1 H2
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H2
  have hx2 : P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow c m ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (d * (I.sin (a + b * x))⁻¹) m ≠ 0 := (L.pow_ne hl1)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (d * X1⁻¹) n = X4 at *
  generalize P.pow (d * X1⁻¹) m = X5 at *
  generalize P.pow c m = X6 at *
  generalize X6 = X7 at *
  field_simp
  ring

theorem rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate.heads
    rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate.heads, rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting.heads],
        fun E _ => rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)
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

theorem rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting.heads rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting .complex :=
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

theorem rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting.heads rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting.heads], fun E _ => rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.conditions rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.body rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.result rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .sec (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.fn .sec
      (a + b * x)) n * ((c * I.fn .sec (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6, H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.fn .sec (a + b * x)) n * u * (B * I.fn .sec
      (a + b * x) + C * I.cos (a + b * x) * I.fn .sec (a + b * x) + C))) / I.fn .sec (a + b * x))
      (L.fn.cos_eq_inv_sec (a + b * x)) ?_
  have hx1 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.cos (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.heads rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.heads], fun E _ => rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.heads rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.heads], fun E _ => rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.conditions rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.body rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.result rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .csc (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.fn .csc
      (a + b * x)) n * ((c * I.fn .csc (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6, H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.fn .csc (a + b * x)) n * u * (B * I.fn .csc
      (a + b * x) + C * I.fn .csc (a + b * x) * I.sin (a + b * x) + C))) / I.fn .csc (a + b * x))
      (L.fn.sin_csc (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.sin (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.heads rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.heads], fun E _ => rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.heads rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.heads], fun E _ => rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.conditions rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.body rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.result rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .sec (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.fn .sec
      (a + b * x)) n * ((c * I.fn .sec (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.fn .sec (a + b * x)) n * C * u * (I.cos
      (a + b * x) * I.fn .sec (a + b * x) + 1))) / I.fn .sec (a + b * x)) (L.fn.cos_eq_inv_sec
      (a + b * x)) ?_
  have hx1 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  generalize I.fn .sec (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.cos (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.heads rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.heads], fun E _ => rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.heads rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.heads], fun E _ => rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.conditions rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.body rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.result rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c * I.fn .csc (a + b * x)) (e := n + -1 * 2) (r := P.pow (c * I.fn .csc
      (a + b * x)) n * ((c * I.fn .csc (a + b * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * I.fn .csc (a + b * x)) n * C * u * (I.fn .csc
      (a + b * x) * I.sin (a + b * x) + 1))) / I.fn .csc (a + b * x)) (L.fn.sin_csc (a + b * x)) ?_
  have hx1 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize I.sin (a + b * x) = X3 at *
  field_simp
  ring

theorem rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.heads rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.heads], fun E _ => rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.heads rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.heads], fun E _ => rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.conditions rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.body rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.result rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := I.fn .sec (a + b * x)) (e := n + 1) (r := P.pow (I.fn .sec
      (a + b * x)) n * I.fn .sec (a + b * x)) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.fn .sec (a + b * x)) (e := n + 2) (r := P.pow (I.fn .sec
      (a + b * x)) n * I.fn .sec (a + b * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H12, H9⟩, H12, H12⟩, ?_⟩
  ring

theorem rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.heads rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.heads], fun E _ => rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.heads rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.heads], fun E _ => rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.conditions rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.body rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.result rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := I.fn .csc (a + b * x)) (e := n + 1) (r := P.pow (I.fn .csc
      (a + b * x)) n * I.fn .csc (a + b * x)) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.fn .csc (a + b * x)) (e := n + 2) (r := P.pow (I.fn .csc
      (a + b * x)) n * I.fn .csc (a + b * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H12, H9⟩, H12, H12⟩, ?_⟩
  ring

theorem rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.heads rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.heads], fun E _ => rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.heads rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.heads], fun E _ => rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_03Rule013FunctionTimesLinearInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.body)
      rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.result rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule013FunctionTimesLinearInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule013FunctionTimesLinearInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨(L.fn.sec_of _ hF), (L.fn.sec_of _ hF), inv_ne_zero (hF)⟩, ?_⟩
  generalize I.cos (a + b * x) = X1 at *
  field_simp
  ring

theorem rubi04_07_03Rule013FunctionTimesLinearInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.heads rubi04_07_03Rule013FunctionTimesLinearInCosRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule013FunctionTimesLinearInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule013FunctionTimesLinearInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.heads rubi04_07_03Rule013FunctionTimesLinearInCosRewriting .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule013FunctionTimesLinearInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule014FunctionTimesLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.body)
      rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.result rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule014FunctionTimesLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule014FunctionTimesLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨(L.fn.csc_of _ hF), (L.fn.csc_of _ hF), inv_ne_zero (hF)⟩, ?_⟩
  generalize I.sin (a + b * x) = X1 at *
  field_simp
  ring

theorem rubi04_07_03Rule014FunctionTimesLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.heads rubi04_07_03Rule014FunctionTimesLinearInSinRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule014FunctionTimesLinearInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule014FunctionTimesLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.heads rubi04_07_03Rule014FunctionTimesLinearInSinRewriting .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule014FunctionTimesLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.body)
      rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.result rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨⟨(L.fn.sec_of _ hF), (L.fn.sec_of _ hF)⟩, (L.fn.sec_of _ hF), pow_ne_zero _ (inv_ne_zero
      (hF))⟩, ?_⟩
  generalize I.cos (a + b * x) = X1 at *
  field_simp
  ring

theorem rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.heads rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.heads rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.body)
      rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.result rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨⟨(L.fn.csc_of _ hF), (L.fn.csc_of _ hF)⟩, (L.fn.csc_of _ hF), pow_ne_zero _ (inv_ne_zero
      (hF))⟩, ?_⟩
  generalize I.sin (a + b * x) = X1 at *
  field_simp
  ring

theorem rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.heads rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.heads rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
    ((rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.body)
      rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.result rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨(L.fn.sec_of _ hF), (L.fn.sec_of _ hF), pow_ne_zero _ (inv_ne_zero (hF))⟩, ?_⟩
  generalize I.cos (a + b * x) = X1 at *
  field_simp
  ring

theorem rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.heads rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.heads rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cos (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul
          (.var "b") (.var "x")))) (.int (-1)))) rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.body)
      rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.result rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "C" = C at *
  have hdu : I.ext.fnDefined "u" [x] := hF.2
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨H1, H2, H3⟩ := hc
  refine ⟨⟨(L.fn.csc_of _ hF), (L.fn.csc_of _ hF), pow_ne_zero _ (inv_ne_zero (hF))⟩, ?_⟩
  generalize I.sin (a + b * x) = X1 at *
  field_simp
  ring

theorem rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.heads rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.heads rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_sin (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide)
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
    ((rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

end OSR.Rubi
