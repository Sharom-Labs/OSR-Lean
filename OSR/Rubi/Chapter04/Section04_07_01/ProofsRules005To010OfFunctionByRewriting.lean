module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_01.StatedRules001To026
public import OSR.Toolkit.MonomialPower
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

end OSR.Rubi
